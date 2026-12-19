import ResidualBinaryClauseMinimum

namespace CanonicalResidual.BinaryClauseMinimum

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (Fits extendFromPairTests)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Oracle build precedes conflict_exact)

set_option maxRecDepth 8000
set_option maxHeartbeats 5800000

private theorem all_pins {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (live : f.Satisfiable) {ps : Row}
    (pairs : ∀ l ∈ ps,∀ t ∈ ps,Model f [l,t]) : Model f ps := by
  apply extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority f thin)
  intro ps' size sub
  rcases ps' with _ | ⟨l,_ | ⟨t,_ | ⟨u,us⟩⟩⟩
  · exact ⟨live.choose,live.choose_spec,by simp [Fits]⟩
  · have used := sub l List.mem_cons_self
    obtain ⟨a,valid,holds⟩ := pairs l used l used
    exact ⟨a,valid,fun _ h => holds _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))⟩
  · exact pairs l (sub l List.mem_cons_self) t (sub t (List.mem_cons_of_mem _ List.mem_cons_self))
  · simp at size

def discard (p : Oracle × Row) : Bool := p.1.1 || p.2.any fun l => p.2.any fun t => precedes p.1 l.negate t

theorem discard_exact {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (r : Row) :
    discard (build f,r) = true ↔ ¬ Falsifiable f r := by
  have base : (build f).1 = true ↔ ¬ f.Satisfiable := conflict_exact thin
  constructor
  · intro dropped concrete
    rcases Bool.or_eq_true_iff.mp dropped with bad | cross
    · obtain ⟨a,valid,_⟩ := concrete
      exact (base.mp bad) ⟨a,valid⟩
    · obtain ⟨l,hl,other⟩ := List.any_eq_true.mp cross
      obtain ⟨t,ht,forced⟩ := List.any_eq_true.mp other
      obtain ⟨a,valid,pins⟩ := concrete
      have left := pins l.negate (List.mem_map_of_mem hl)
      have right := pins t.negate (List.mem_map_of_mem ht)
      exact ((negated_value a t).mp right) ((table_exact thin _ _).mp forced a valid left)
  · intro noModel
    apply Bool.eq_true_of_not_eq_false
    intro retained
    have no : (build f).1 ≠ true := fun bad => Bool.false_ne_true
      (retained.symm.trans (Bool.or_eq_true_iff.mpr (.inl bad)))
    have baseSat : f.Satisfiable := Classical.byContradiction (fun unsat => no (base.mpr unsat))
    apply noModel
    apply all_pins thin baseSat
    intro l hl t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    apply pair_live.mpr
    rw [double_negate]
    intro impossible
    have query := (table_exact thin _ _).mpr impossible
    have found : discard (build f,r) = true := Bool.or_eq_true_iff.mpr (.inr
      (List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,query⟩⟩))
    exact Bool.false_ne_true (retained.symm.trans found)

def eligible (o : Oracle) (r : Row) : Row := r.dedup.filter fun l => !precedes o l l.negate

theorem eligible_sublist (o : Oracle) (r : Row) : (eligible o r).Sublist r :=
  List.filter_sublist.trans (List.dedup_sublist r)

theorem eligible_exact {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {r : Row} {l : Lit} :
    l ∈ eligible (build f) r ↔ l ∈ r ∧ Model f [l] := by
  simp only [eligible,List.mem_filter,List.mem_dedup,Bool.not_eq_true',Bool.eq_false_iff,literal_live]
  exact and_congr_right fun _ => not_congr (table_exact thin l l.negate)

theorem eligible_relative {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (r : Row) :
    Relative f (eligible (build f) r) r := by
  intro a valid
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,holds⟩
    exact ⟨l,(eligible_exact thin).mp used |>.1,holds⟩
  · rintro ⟨l,used,holds⟩
    exact ⟨l,(eligible_exact thin).mpr ⟨used,a,valid,fun p hp => (List.mem_singleton.mp hp).symm ▸ holds⟩,holds⟩

def dominated (p : (Oracle × Row) × Lit) : Bool :=
  p.1.2.any fun t => (p.2 != t) && precedes p.1.1 p.2 t

def select (p : Oracle × Row) : Option Lit := p.2.find? fun l => dominated (p,l)

def erase (p : Row × Lit) : Row := p.1.filter (· != p.2)

def eraseStep (o : Oracle) (r : Row) : Row := (select (o,r)).elim r (fun l => erase (r,l))

theorem eraseStep_sublist (o : Oracle) (r : Row) : (eraseStep o r).Sublist r := by
  cases h : select (o,r) <;> simp only [eraseStep,h,Option.elim_some,Option.elim_none]
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem select_exact {o : Oracle} {r : Row} {l : Lit} (found : select (o,r) = some l) :
    l ∈ r ∧ ∃ t ∈ r,l ≠ t ∧ precedes o l t = true := by
  have hit := List.find?_some (p := fun l => dominated ((o,r),l)) found
  exact ⟨List.mem_of_find?_eq_some found,by simpa [dominated,List.any_eq_true,Bool.and_eq_true] using hit⟩

theorem eraseStep_relative {f : CNF Nat} (thin : ∀ s ∈ f,s.length ≤ 2) (r : Row) :
    Relative f (eraseStep (build f) r) r := by
  intro a model
  cases found : select (build f,r) with
  | none => simp [eraseStep,found]
  | some l =>
    obtain ⟨_,t,used,apart,edge⟩ := select_exact found
    rw [eraseStep,found,Option.elim_some,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨x,has,yes⟩
      exact ⟨x,(List.mem_filter.mp has).1,yes⟩
    · rintro ⟨x,here,yes⟩
      by_cases same : x = l
      · subst x
        exact ⟨t,List.mem_filter.mpr ⟨used,by simpa using apart.symm⟩,(table_exact thin _ _).mp edge a model yes⟩
      · exact ⟨x,List.mem_filter.mpr ⟨here,by simpa using same⟩,yes⟩

theorem eraseStep_decreases {o : Oracle} {r : Row} (changed : eraseStep o r ≠ r) :
    (eraseStep o r).length < r.length :=
  Nat.lt_of_not_ge (fun h => changed ((eraseStep_sublist o r).eq_of_length_le h))

theorem iterate_sublist (o : Oracle) (fuel : Nat) (r : Row) : ((eraseStep o)^[fuel] r).Sublist r := by
  induction fuel generalizing r with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (eraseStep_sublist o r)

theorem iterate_relative {f : CNF Nat} (thin : ∀ s ∈ f,s.length ≤ 2) (fuel : Nat) (r : Row) :
    Relative f ((eraseStep (build f))^[fuel] r) r := by
  induction fuel generalizing r with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    intro a model
    exact (ih _ a model).trans (eraseStep_relative thin r a model)

theorem iterate_fixed (o : Oracle) (fuel : Nat) (r : Row) (enough : r.length ≤ fuel) :
    eraseStep o ((eraseStep o)^[fuel] r) = (eraseStep o)^[fuel] r := by
  induction fuel generalizing r with
  | zero =>
    by_contra diff
    have smaller := eraseStep_decreases (o := o) (r := r) diff
    omega
  | succ n ih =>
    by_cases done : eraseStep o r = r
    · simpa only [Function.iterate_fixed done] using done
    · have less := eraseStep_decreases done
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem fixed_irredundant {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {r : Row} (fixed : eraseStep (build f) r = r) :
    Irredundant f r := by
  intro l used t seen apart possible
  have hit : dominated ((build f,r),l) = true := List.any_eq_true.mpr
    ⟨t,seen,Bool.and_eq_true_iff.mpr ⟨by simpa using apart,(table_exact thin _ _).mpr possible⟩⟩
  cases h : select (build f,r) with
  | none =>
    have failed := List.find?_eq_none.mp h l used
    rw [hit] at failed
    contradiction
  | some x =>
    have part := (select_exact h).1
    have gone : x ∈ erase (r,x) := by
      have eq : erase (r,x) = r := by simpa [eraseStep,h] using fixed
      exact eq.symm ▸ part
    simp [erase] at gone

def trim (o : Oracle) (r : Row) : Row :=
  let start := eligible o r
  (eraseStep o)^[start.length] start

theorem trim_sublist (o : Oracle) (r : Row) : (trim o r).Sublist r :=
  (iterate_sublist o _ _).trans (eligible_sublist o r)

theorem trim_relative {f : CNF Nat} (thin : ∀ s ∈ f,s.length ≤ 2) (r : Row) : Relative f (trim (build f) r) r :=
  fun a model => (iterate_relative thin _ _ a model).trans (eligible_relative thin r a model)

theorem trim_minimum {f : CNF Nat} (thin : ∀ s ∈ f,s.length ≤ 2) {r s : Row}
    (fails : Falsifiable f r) (same : Relative f r s) : (trim (build f) r).length ≤ s.length := by
  let t := trim (build f) r
  let start := eligible (build f) r
  have sub : t.Sublist start := iterate_sublist _ _ _
  have live : ∀ l ∈ t,Model f [l] := fun l h => ((eligible_exact thin).mp (sub.subset h)).2
  have unique : t.Nodup := sub.nodup ((List.nodup_dedup r).filter _)
  have minimal := fixed_irredundant thin (iterate_fixed (build f) start.length start le_rfl)
  have canFail : Falsifiable f t := by
    obtain ⟨a,base,off⟩ := (falsifiable_iff f r).mp fails
    exact (falsifiable_iff f t).mpr ⟨a,base,Bool.eq_false_iff.mpr (fun yes =>
      Bool.false_ne_true (off.symm.trans (((trim_relative thin r) a base).mp yes)))⟩
  exact equivalent_width_lower thin canFail live unique minimal (fun a base => (trim_relative thin r a base).trans (same a base))

end CanonicalResidual.BinaryClauseMinimum
