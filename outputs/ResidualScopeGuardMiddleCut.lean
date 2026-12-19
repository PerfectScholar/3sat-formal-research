import ResidualScopeGuardManyChainsRecognition
import ResidualCrossingProjection
import ResidualBinarySaturationEntry
import ResidualScopeGuardImplicationTable

/-! Remove a middle cut when the remaining two cuts jointly cover its exterior assignments. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain (Lit)
open Std.Sat (Literal)

abbrev Anchors := Lit × Lit
abbrev Trial := CNF Nat × Anchors
abbrev Phases := CNF Nat × (CNF Nat × CNF Nat)

def touches (p : Anchors) (c : Clause Nat) : Bool := CommonPivot.touches p.1.1 c || CommonPivot.touches p.2.1 c

def exterior (p : Trial) : CNF Nat := p.1.filter (fun c => !touches p.2 c)
def incident (p : Trial) : CNF Nat := p.1.filter (touches p.2)

def bit (l : Lit) (s : Bool) : Bool := if s then l.2 else !l.2

def sectionAt (p : Trial) (l r : Bool) : CNF Nat :=
  ((incident p).restrict p.2.1.1 (bit p.2.1 l)).restrict p.2.2.1 (bit p.2.2 r)

def prepare (p : Trial) : Phases := (sectionAt p false true, sectionAt p true true, sectionAt p false false)

def ban (p : Anchors) : Clause Nat := [p.1,p.2.negate]

def units (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 1)

def clauseHead (r : Clause Nat) : Lit := r.getD 0 (0,false)

def entailRow (o : GuardImplicationTable.Oracle) (r : Clause Nat) : Bool :=
  let l := clauseHead r
  if r.isEmpty then o.1 else
    GuardImplicationTable.precedes o l.negate (if r.length = 1 then l else r.getD 1 (0,false))

def entail (p : CNF Nat × CNF Nat) : Bool :=
  let o := GuardImplicationTable.build p.1
  p.2.all (entailRow o)

def covered (base : CNF Nat) (s : Phases) : Bool :=
  units s.1 && (units s.2.1 && (units s.2.2 &&
    entail (base ++ s.1,CrossingProjection.resolve s.2)))

def removable (p : Trial) : Bool :=
  decide (p.2.1.1 ≠ p.2.2.1) && covered (GuardFactor.frame (exterior p)) (prepare p)

def add (f : CNF Nat) (p : Anchors) : CNF Nat :=
  if f.contains (ban p) || !removable (f,p) then f else ban p :: f

def writePhase (p : Anchors) (a : Nat → Bool) (l r : Bool) : Nat → Bool :=
  Function.update (Function.update a p.2.1 (bit p.2 r)) p.1.1 (bit p.1 l)

theorem section_eval (p : Trial) (a : Nat → Bool) (l r : Bool) :
    (sectionAt p l r).eval a = (incident p).eval (writePhase p.2 a l r) := by
  simp only [sectionAt,writePhase,CNF.eval_restrict]

private theorem outside_name {p : Trial} {v : Nat} (seen : v ∈ (exterior p).vars) :
    v ≠ p.2.1.1 ∧ v ≠ p.2.2.1 := by
  obtain ⟨c,hc,b,hit⟩ := CNF.mem_vars.mp seen
  have none := (List.mem_filter.mp hc).2
  have noTouch : touches p.2 c = false := by simpa only [Bool.not_eq_true'] using none
  constructor <;> intro eq
  · have yes := (CommonPivot.touches_iff ..).mpr ⟨(v,b),hit,eq⟩
    simp [touches,yes] at noTouch
  · have yes := (CommonPivot.touches_iff ..).mpr ⟨(v,b),hit,eq⟩
    simp [touches,yes] at noTouch

theorem exterior_eval (p : Trial) (a : Nat → Bool) (l r : Bool) :
    (exterior p).eval (writePhase p.2 a l r) = (exterior p).eval a := by
  apply CNF.eval_congr
  intro v used
  obtain ⟨left,right⟩ := outside_name used
  simp [writePhase,Function.update_of_ne,left,right]

theorem split_eval (p : Trial) (a : Nat → Bool) :
    p.1.eval a = true ↔ (exterior p).eval a = true ∧ (incident p).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · exact fun h => ⟨fun _ seen => h _ (List.mem_filter.mp seen).1,fun _ seen => h _ (List.mem_filter.mp seen).1⟩
  · rintro ⟨out,inside⟩ c hc
    cases on : touches p.2 c
    · exact out c (List.mem_filter.mpr ⟨hc,by simp [on]⟩)
    · exact inside c (List.mem_filter.mpr ⟨hc,on⟩)

private theorem entails_pair {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (l r : Lit) :
    GuardImplicationTable.precedes (GuardImplicationTable.build f) l.negate r = true ↔
      ∀ a, f.eval a = true → Clause.eval a [l,r] = true := by
  rw [GuardImplicationTable.precedes_exact width]
  have neg : ProjectionWidth.Unate.flip l.negate = l := by cases l with | mk v b => cases b <;> rfl
  simp only [GuardAnchorOrder.Precedes,← GuardAnchorOrder.edge_eval,neg]

private theorem entailRow_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {r : Clause Nat}
    (small : r.length ≤ 2) : entailRow (GuardImplicationTable.build f) r = true ↔
      ∀ a, f.eval a = true → r.eval a = true := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,more⟩⟩⟩
  · change GuardImplicationTable.conflict f (GuardImplicationTable.collect (GuardImplicationTable.graph f)) = true ↔ _
    rw [GuardImplicationTable.conflict_exact width]
    simp [CNF.Satisfiable,Clause.eval_nil]
  · simpa [entailRow,clauseHead,Clause.eval_cons,Clause.eval_nil] using entails_pair width l l
  · simpa [entailRow,clauseHead] using entails_pair width l m
  · simp at small

theorem entail_exact {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (targets : ∀ r ∈ g,r.length ≤ 2) :
    entail (f,g) = true ↔ ∀ a, f.eval a = true → g.eval a = true := by
  simp only [entail,List.all_eq_true,CNF.eval_eq_true_iff]
  constructor
  · exact fun h a base r used => (entailRow_exact width (targets r used)).mp (h r used) a
      ((CNF.eval_eq_true_iff ..).mpr base)
  · exact fun h r used => (entailRow_exact width (targets r used)).mpr
      (fun a base => h a ((CNF.eval_eq_true_iff ..).mp base) r used)

theorem covered_exact {base : CNF Nat} (width : ∀ c ∈ base, c.length ≤ 2) (s : Phases) :
    covered base s = true ↔
    (∀ c ∈ s.1,c.length ≤ 1) ∧ (∀ c ∈ s.2.1,c.length ≤ 1) ∧ (∀ c ∈ s.2.2,c.length ≤ 1) ∧
      (∀ a, base.eval a = true → s.1.eval a = true → s.2.1.eval a = true ∨ s.2.2.eval a = true) := by
  simp only [covered,units,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine and_congr_right fun middle => and_congr_right fun front => and_congr_right fun back => ?_
  have context : ∀ c ∈ base ++ s.1, c.length ≤ 2 := fun c h => (List.mem_append.mp h).elim
    (width c) (fun used => (middle c used).trans (by decide))
  have targets : ∀ c ∈ CrossingProjection.resolve s.2,c.length ≤ 2 := by
    intro c used
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [List.length_append]
    exact Nat.add_le_add (front l hl) (back r hr)
  rw [entail_exact context targets]
  simp only [CNF.eval_append,Bool.and_eq_true,CrossingProjection.eval_resolve]
  exact forall_congr' fun _ => and_imp

private theorem ban_false {p : Anchors} {a : Nat → Bool} (h : (ban p).eval a = false) :
    a p.1.1 = !p.1.2 ∧ a p.2.1 = p.2.2 := by
  rcases p with ⟨⟨u,b⟩,⟨v,c⟩⟩
  cases b <;> cases c <;> cases hu : a u <;> cases hv : a v <;>
    simp_all [ban,Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate]

private theorem middle_model {p : Trial} {a : Nat → Bool} (h : (ban p.2).eval a = false)
    (model : (incident p).eval a = true) : (prepare p).1.eval a = true := by
  obtain ⟨l,r⟩ := ban_false h
  rw [prepare,section_eval]
  have same : writePhase p.2 a false true = a := by
    have hR : Function.update a p.2.2.1 p.2.2.2 = a := Function.update_eq_self_iff.mpr r.symm
    have hL : Function.update a p.2.1.1 (!p.2.1.2) = a := Function.update_eq_self_iff.mpr l.symm
    change Function.update (Function.update a p.2.2.1 p.2.2.2) p.2.1.1 (!p.2.1.2) = a
    rw [hR,hL]
  rwa [same]

private theorem other_cut_passes {p : Anchors} (distinct : p.1.1 ≠ p.2.1) (a : Nat → Bool) (s : Bool) :
    (ban p).eval (writePhase p a s s) = true := by
  rcases p with ⟨⟨u,b⟩,⟨v,c⟩⟩
  change u ≠ v at distinct
  have reversed : v ≠ u := Ne.symm distinct
  cases s <;> simp [ban,writePhase,bit,Function.update_of_ne,reversed,Clause.eval_cons,Literal.eval,Std.Sat.Literal.negate]

theorem restore_nonmiddle {p : Trial} (ready : removable p = true) {a : Nat → Bool}
    (model : p.1.eval a = true) :
    ∃ b : Nat → Bool, CNF.eval b (ban p.2 :: p.1) = true ∧
      ∀ v, v ≠ p.2.1.1 → v ≠ p.2.2.1 → b v = a v := by
  cases cut : (ban p.2).eval a with
  | true => exact ⟨a,by simp [CNF.eval_cons,cut,model],fun _ _ _ => rfl⟩
  | false =>
    obtain ⟨outside,inside⟩ := (split_eval p a).mp model
    have middle := middle_model cut inside
    have width : ∀ c ∈ GuardFactor.frame (exterior p),c.length ≤ 2 := fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2
    have basis : (GuardFactor.frame (exterior p)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun c used => (CNF.eval_eq_true_iff ..).mp outside c (List.mem_filter.mp used).1
    obtain ⟨distinct,pass⟩ := Bool.and_eq_true_iff.mp ready
    have choice := ((covered_exact width _).mp pass).2.2.2 a basis middle
    have build (s : Bool) (hit : (sectionAt p s s).eval a = true) :
        CNF.eval (writePhase p.2 a s s) (ban p.2 :: p.1) = true := by
      rw [section_eval] at hit
      rw [CNF.eval_cons,Bool.and_eq_true]
      exact ⟨other_cut_passes (of_decide_eq_true distinct) a s,
        (split_eval _ _).mpr ⟨(exterior_eval ..).trans outside,hit⟩⟩
    obtain ⟨s,hit⟩ : ∃ s, (sectionAt p s s).eval a = true := choice.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    refine ⟨writePhase p.2 a s s,build s hit,?_⟩
    intro v hl hr
    simp [writePhase,Function.update_of_ne,hl,hr]

theorem add_sat (f : CNF Nat) (p : Anchors) : (add f p).Satisfiable ↔ f.Satisfiable := by
  unfold add
  split
  · rfl
  · rename_i used
    have yes : removable (f,p) = true := by
      cases test : removable (f,p) <;> simp_all
    refine ⟨?_,?_⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(Bool.and_eq_true_iff.mp model).2⟩
    · rintro ⟨a,model⟩
      obtain ⟨b,good,_⟩ := restore_nonmiddle yes model
      exact ⟨b,good⟩

def anchors (c : Clause Nat) : Anchors := (c.getD 0 (0,false),c.getD 1 (0,false))

def candidates (p : GuardManyChains.Instance) : List Anchors :=
  (p.2.filter (fun c => decide (c.length = 2))).map anchors

def schedule (p : GuardManyChains.Instance) : List Anchors := (List.range (candidates p).length).flatMap fun _ => candidates p

def normalize (p : GuardManyChains.Instance) : CNF Nat := (schedule p).foldl add p.1

def solve (p : GuardManyChains.Instance) : Option Bool := LocalBinary.tryBinary (normalize p)

theorem schedule_size (p : GuardManyChains.Instance) : (schedule p).length = (candidates p).length ^ 2 := by
  simp [schedule,List.length_flatMap,pow_two]

theorem normalize_sat (p : GuardManyChains.Instance) : (normalize p).Satisfiable ↔ p.1.Satisfiable := by
  have loop (xs : List Anchors) (f : CNF Nat) : (xs.foldl add f).Satisfiable ↔ f.Satisfiable := by
    induction xs generalizing f with
    | nil => rfl
    | cons q qs ih => exact (ih (add f q)).trans (add_sat f q)
  exact loop _ _

theorem solve_exact {p : GuardManyChains.Instance} {b : Bool} (found : solve p = some b) : b = true ↔ p.1.Satisfiable :=
  (LocalBinary.binary_answer_correct (normalize p) b found).trans (normalize_sat p)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
