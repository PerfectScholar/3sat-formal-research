import ResidualAffineCoverAliasContactProjection

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConsequenceClosure (signedNames signedNames_mem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 9200
set_option maxHeartbeats 1700000

def tripleRow (t : SignedTriple) : Clause Nat := [t.1.negate,t.2.1.negate,t.2.2.negate]

def packet (cache : List SignedTriple) : CNF Nat := cache.map tripleRow ++ Projection.fromCache cache

def proposals (f : CNF Nat) : CNF Nat := packet (refuted f)

theorem proposals_exact (f : CNF Nat) : proposals f = learned f ++ Projection.project f := rfl

def Covered (f : CNF Nat) (r : Clause Nat) : Prop :=
  ∃ s ∈ f,s.length ≤ r.length ∧ s ⊆ r

def covers (p : CNF Nat × Clause Nat) : Bool :=
  Closure.covers (p.1.filter (fun s => decide (s.length ≤ p.2.length)),p.2)

theorem covers_exact {f : CNF Nat} {r : Clause Nat} : covers (f,r) = true ↔ Covered f r := by
  rw [covers,Closure.covers_exact]
  simp only [Covered,List.mem_filter,decide_eq_true_eq,and_assoc]

def fresh (f : CNF Nat) : CNF Nat :=
  (proposals f).dedup.filter fun r => !covers (f,r)

theorem mem_fresh {f : CNF Nat} {r : Clause Nat} :
    r ∈ fresh f ↔ (r ∈ learned f ∨ r ∈ Projection.project f) ∧ ¬ Covered f r := by
  simp [fresh,proposals_exact,Bool.eq_false_iff,covers_exact]

def advance (f : CNF Nat) : CNF Nat := f ++ fresh f

theorem advance_covers {f : CNF Nat} {r : Clause Nat}
    (proposed : r ∈ learned f ∨ r ∈ Projection.project f) : Covered (advance f) r := by
  by_cases h : Covered f r
  · obtain ⟨s,seen,small,sub⟩ := h
    exact ⟨s,List.mem_append_left _ seen,small,sub⟩
  · exact ⟨r,List.mem_append_right _ (mem_fresh.mpr ⟨proposed,h⟩),le_rfl,fun _ seen => seen⟩

theorem advance_fixed_iff {f : CNF Nat} : advance f = f ↔
    ∀ r, (r ∈ learned f ∨ r ∈ Projection.project f) → Covered f r := by
  constructor
  · intro fixed r proposed
    simpa only [fixed] using advance_covers proposed
  · intro covered
    have empty : fresh f = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr =>
      (mem_fresh.mp hr).2 (covered r (mem_fresh.mp hr).1)
    simp [advance,empty]

private theorem clause_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (proposed : r ∈ learned f ∨ r ∈ Projection.project f) (model : f.eval a = true) :
    r.eval a = true := by
  rcases proposed with triple | pair
  · have yes := (addLearned_eval f a).trans model
    exact (CNF.eval_eq_true_iff ..).mp yes r (List.mem_append_right _ triple)
  · obtain ⟨p,rfl⟩ := Projection.project_rows pair
    exact Projection.denial_sound pair model

theorem advance_eval (f : CNF Nat) (a : Nat → Bool) : (advance f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,advance,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    clause_sound (mem_fresh.mp hr).1 model⟩⟩

private theorem clause_sources {f : CNF Nat} {r : Clause Nat}
    (proposed : r ∈ learned f ∨ r ∈ Projection.project f) :
    (r.length = 2 ∨ r.length = 3) ∧ ∀ l ∈ r,l.1 ∈ f.distinctVars := by
  rcases proposed with triple | pair
  · obtain ⟨⟨p,q,w⟩,seen,rfl⟩ := List.mem_map.mp triple
    have used := (refuted_exact.mp seen).1
    refine ⟨Or.inr rfl,?_⟩
    intro l hl
    change l ∈ [p.negate,q.negate,w.negate] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact used.1
    · exact used.2.1
    · exact used.2.2
  · obtain ⟨p,rfl⟩ := Projection.project_rows pair
    obtain ⟨_,used,_,_⟩ := (Projection.project_exact f p).mp pair
    refine ⟨Or.inl rfl,?_⟩
    intro l hl
    simp only [Projection.denial,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact used.1
    · exact used.2.1

theorem advance_names (f : CNF Nat) : (advance f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,hl⟩
  · exact CNF.mem_distinctVars.mp ((clause_sources (mem_fresh.mp new).1).2 (v,b) hl)

private def catalog (f : CNF Nat) : CNF Nat :=
  let names := signedNames f.distinctVars
  names.flatMap fun p => names.flatMap fun q => [p,q] :: names.map fun r => [p,q,r]

def quota (f : CNF Nat) : Nat :=
  let n := 2*f.distinctVars.length
  n*n*(1+n)

private theorem signed_count (names : List Nat) : (signedNames names).length = 2*names.length := by
  induction names with
  | nil => rfl
  | cons v tail ih =>
    simp only [signedNames,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem catalog_cap (f : CNF Nat) : (catalog f).length ≤ quota f := by
  have size := signed_count f.distinctVars
  have bound : (catalog f).length ≤
      (signedNames f.distinctVars).length * ((signedNames f.distinctVars).length *
      (1+(signedNames f.distinctVars).length)) := by
    exact List.length_flatMap_le (fun _ _ => List.length_flatMap_le (fun _ _ => by simp [Nat.add_comm]))
  simpa only [quota,size,Nat.mul_assoc] using bound

private theorem in_catalog {f g : CNF Nat} (inside : g.vars ⊆ f.vars) {r : Clause Nat}
    (proposed : r ∈ learned g ∨ r ∈ Projection.project g) : r ∈ catalog f := by
  obtain ⟨size,sources⟩ := clause_sources proposed
  have member {l : Literal Nat} (seen : l ∈ r) : l ∈ signedNames f.distinctVars := by
    rcases l with ⟨v,b⟩
    exact signedNames_mem.mpr (CNF.mem_distinctVars.mpr (inside (CNF.mem_distinctVars.mp (sources _ seen))))
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,tail⟩⟩⟩⟩
  · simp at size
  · simp at size
  · exact List.mem_flatMap.mpr ⟨u,member (by simp),List.mem_flatMap.mpr
      ⟨v,member (by simp),List.mem_cons_self⟩⟩
  · exact List.mem_flatMap.mpr ⟨u,member (by simp),List.mem_flatMap.mpr
      ⟨v,member (by simp),List.mem_cons_of_mem _ (List.mem_map_of_mem (member (by simp)))⟩⟩
  · simp at size

private structure Bounded (f g : CNF Nat) : Prop where
  names : g.vars ⊆ f.vars
  added : ∃ extra : CNF Nat,g = f ++ extra ∧ extra.Nodup ∧ extra ⊆ catalog f

private theorem initial (f : CNF Nat) : Bounded f f := ⟨fun _ h => h,[],by simp⟩

private theorem bounded_step {f g : CNF Nat} (h : Bounded f g) : Bounded f (advance g) := by
  obtain ⟨extra,same,uniq,space⟩ := h.added
  refine ⟨fun _ seen => h.names (advance_names g seen),extra ++ fresh g,?_,?_,?_⟩
  · simp [advance,← List.append_assoc,← same]
  · refine List.nodup_append.mpr ⟨uniq,(List.nodup_dedup _).filter _,?_⟩
    intro old hold new hnew eq
    subst new
    have present : old ∈ g := same ▸ List.mem_append_right f hold
    exact (mem_fresh.mp hnew).2 ⟨old,present,le_rfl,fun _ seen => seen⟩
  · intro r seen
    exact (List.mem_append.mp seen).elim (fun hr => space hr)
      (fun hr => in_catalog h.names (mem_fresh.mp hr).1)

private theorem bounded_length {f g : CNF Nat} (h : Bounded f g) : g.length ≤ f.length + quota f := by
  obtain ⟨extra,rfl,uniq,space⟩ := h.added
  rw [List.length_append]
  exact Nat.add_le_add_left ((uniq.length_le_of_subset space).trans (catalog_cap f)) _

private theorem strict_growth {g : CNF Nat} (changed : advance g ≠ g) : g.length < (advance g).length := by
  have present : fresh g ≠ [] := fun nil => changed (by simp [advance,nil])
  simpa only [advance,List.length_append] using
    (Nat.lt_add_of_pos_right (n := g.length) (List.length_pos_iff.mpr present))

private theorem stable_after {f g : CNF Nat} (n : Nat) (bound : Bounded f g)
    (enough : f.length + quota f - g.length ≤ n) : advance (advance^[n] g) = advance^[n] g := by
  induction n generalizing g with
  | zero =>
    by_contra h
    have greater := strict_growth (g := g) h
    have cap := bounded_length (bounded_step bound)
    omega
  | succ n ih =>
    by_cases halt : advance g = g
    · simpa only [Function.iterate_fixed halt] using halt
    · have greater := strict_growth halt
      rw [Function.iterate_succ_apply]
      exact ih (bounded_step bound) (by omega)

abbrev State := Bool × CNF Nat

def drive (s : State) : State :=
  if s.1 then s else
    let extra := fresh s.2
    (extra.isEmpty,s.2 ++ extra)

private theorem drive_tracks {s : State} (stopped : s.1 = true → advance s.2 = s.2) :
    (drive s).2 = advance s.2 ∧ ((drive s).1 = true → advance (drive s).2 = (drive s).2) := by
  cases flag : s.1
  · simp only [drive,flag,Bool.false_eq_true,ite_false,List.isEmpty_iff]
    exact ⟨rfl,fun nil => by simp [advance,nil]⟩
  · simp [drive,flag,stopped flag]

theorem drive_iterate (f : CNF Nat) (n : Nat) :
    (drive^[n] (false,f)).2 = advance^[n] f ∧
      ((drive^[n] (false,f)).1 = true → advance (drive^[n] (false,f)).2 = (drive^[n] (false,f)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have tracked := drive_tracks ih.2
    exact ⟨tracked.1.trans (congrArg advance ih.1),tracked.2⟩

def close (f : CNF Nat) : CNF Nat := (drive^[quota f] (false,f)).2

theorem close_iterate (f : CNF Nat) : close f = advance^[quota f] f := (drive_iterate f _).1

theorem close_fixed (f : CNF Nat) : advance (close f) = close f := by
  rw [close_iterate]
  exact stable_after (quota f) (initial f) (by omega)

theorem close_eval (f : CNF Nat) (a : Nat → Bool) : (close f).eval a = f.eval a := by
  rw [close_iterate]
  generalize quota f = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',advance_eval,ih]

private theorem iterate_bound (f : CNF Nat) (n : Nat) : Bounded f (advance^[n] f) := by
  induction n with
  | zero => exact initial f
  | succ n ih => rw [Function.iterate_succ_apply']; exact bounded_step ih

theorem iterate_names (f : CNF Nat) (n : Nat) : (advance^[n] f).vars ⊆ f.vars := (iterate_bound f n).names

theorem iterate_length (f : CNF Nat) (n : Nat) : (advance^[n] f).length ≤ f.length + quota f :=
  bounded_length (iterate_bound f n)

theorem iterate_width (f : CNF Nat) (n w : Nat) (three : 3 ≤ w)
    (width : ∀ r ∈ f,(r : Clause Nat).length ≤ w) : ∀ r ∈ advance^[n] f,r.length ≤ w := by
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ih r old
    · rcases (clause_sources (mem_fresh.mp new).1).1 with two | exactThree <;> omega

private theorem iterate_keeps (f : CNF Nat) (n : Nat) : f ⊆ advance^[n] f := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => List.mem_append_left _ (ih h)

theorem close_covers_projection {f : CNF Nat} {r : Clause Nat} (proposed : r ∈ Projection.project f) :
    Covered (close f) r := by
  obtain ⟨s,seen,small,sub⟩ := advance_covers (Or.inr proposed)
  by_cases positive : 0 < quota f
  · obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt positive)
    rw [close_iterate,eq,Function.iterate_succ_apply]
    exact ⟨s,iterate_keeps (advance f) k seen,small,sub⟩
  · obtain ⟨p,rfl⟩ := Projection.project_rows proposed
    obtain ⟨_,uses,_,_⟩ := (Projection.project_exact f p).mp proposed
    have count := List.length_pos_of_mem uses.1
    simp only [quota,not_lt] at positive
    have : 0 < 2 * f.distinctVars.length := by omega
    exact False.elim (Nat.not_lt_of_ge positive (Nat.mul_pos (Nat.mul_pos this this) (by omega)))

def reject (f : CNF Nat) : Bool := !TwoSAT.solve (SourceTorso.binaryRows (close f))

theorem reject_sound {f : CNF Nat} (rejected : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  have fixed : (close f).eval a = true := (close_eval f a).trans ha
  have yes : TwoSAT.solve (SourceTorso.binaryRows (close f)) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨fun _ hr => (SourceTorso.mem_binary.mp hr).2,
      a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp fixed r
        (SourceTorso.mem_binary.mp hr).1⟩
  simp [reject,yes] at rejected

def rejectAfterEarlierClose (f : CNF Nat) : Bool := reject (Closure.close f)

theorem rejectAfterEarlierClose_sound {f : CNF Nat} (rejected : rejectAfterEarlierClose f = true) :
    ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  exact reject_sound rejected ⟨a,(Closure.close_eval f a).trans ha⟩

private theorem covers_short_binary {f g : CNF Nat} (keep : f ⊆ g)
    (projected : ∀ r ∈ Projection.project f,Covered g r)
    {a : Nat → Bool} (model : (SourceTorso.binaryRows g).eval a = true) :
    (Projection.binary f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · obtain ⟨inF,small⟩ := SourceTorso.mem_binary.mp old
    exact (CNF.eval_eq_true_iff ..).mp model r (SourceTorso.mem_binary.mpr ⟨keep inF,small⟩)
  · obtain ⟨s,inG,small,sub⟩ := projected r new
    obtain ⟨p,rfl⟩ := Projection.project_rows new
    have read := (CNF.eval_eq_true_iff ..).mp model s (SourceTorso.mem_binary.mpr ⟨inG,small⟩)
    obtain ⟨l,onS,hit⟩ := (Clause.eval_eq_true_iff ..).mp read
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub onS,hit⟩

theorem reject_retains {f : CNF Nat} (old : Projection.reject f = true) : reject f = true := by
  have keep : f ⊆ close f := by rw [close_iterate]; exact iterate_keeps _ _
  have never : TwoSAT.solve (SourceTorso.binaryRows (close f)) ≠ true := by
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
    exact (Projection.reject_exact f).mp old
      ⟨a,covers_short_binary keep (fun _ hr => close_covers_projection hr) model⟩
  simp [reject,Bool.eq_false_iff.mpr never]

theorem rejectAfterEarlierClose_retains {f : CNF Nat}
    (old : Projection.rejectAfterClose f = true) : rejectAfterEarlierClose f = true :=
  reject_retains old

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
