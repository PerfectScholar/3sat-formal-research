import ResidualSignedChoiceHallCoverageAnchorBinaryConflict

/-! A linear core with both signs can expose a refutation in its binary projection. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BinaryConflict

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def guarded : CNF Nat :=
  [[(0,false),(1,true),(8,true)],[(1,false),(2,true),(9,true)],
   [(2,false),(3,true),(8,true)],[(3,false),(0,true),(9,true)],
   [(4,false),(5,true),(8,true)],[(5,false),(6,true),(9,true)],
   [(6,false),(7,true),(8,true)],[(7,false),(4,true),(9,true)],
   [(0,true),(4,true),(10,false)],[(1,true),(5,false),(10,false)],
   [(2,false),(6,true),(10,false)],[(3,false),(7,false),(10,false)],
   [(8,true),(9,true),(10,true)]]

private def polarityBlock : CNF Nat :=
  [[(0,false),(1,true),(3,true)],[(1,false),(2,true),(4,true)],
   [(2,false),(3,true),(5,true)],[(3,false),(4,true),(6,true)],
   [(4,false),(5,true),(0,true)],[(5,false),(6,true),(1,true)],
   [(6,false),(0,true),(2,true)]]

private def attach (root offset : Nat) : CNF Nat :=
  polarityBlock.relabel (fun v => if v = 0 then root else offset+v)

def balancedGuarded : CNF Nat := guarded ++ (attach 8 10 ++ attach 9 17 ++ attach 10 24)

def guardPair : SeedPair := ((8,true),(9,true))

private def projectedGuard : CNF Nat :=
  (CNF.implicationCycle [0,1,2,3] ++ CNF.implicationCycle [4,5,6,7]) ++
    [[(0,true),(4,true)],[(1,true),(5,false)],[(2,false),(6,true)],
     [(3,false),(7,false)],[(10,true)]]

private theorem shortRefutation : rejects (cofactor (guarded,guardPair),[(10,true)]) = true := by
  have shape : project (cofactor (guarded,guardPair),[(10,true)]) = projectedGuard := by decide
  rw [rejects,shape,Bool.not_eq_true',Bool.eq_false_iff]
  intro checked
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp checked
  have parts : ((CNF.implicationCycle [0,1,2,3]).eval a = true ∧
      (CNF.implicationCycle [4,5,6,7]).eval a = true) ∧
      CNF.eval a [[(0,true),(4,true)],[(1,true),(5,false)],[(2,false),(6,true)],
        [(3,false),(7,false)],[(10,true)]] = true := by
    simpa only [projectedGuard,CNF.eval_append,Bool.and_eq_true_iff] using model
  have x (i : Nat) (used : i ∈ [0,1,2,3]) : a i = a 0 :=
    (CNF.eval_implicationCycle a _).mp parts.1.1 i used 0 (by decide)
  have y (i : Nat) (used : i ∈ [4,5,6,7]) : a i = a 4 :=
    (CNF.eval_implicationCycle a _).mp parts.1.2 i used 4 (by decide)
  have accepted := (CNF.eval_eq_true_iff ..).mp model
  cases atX : a 0 <;> cases atY : a 4
  · have reached := accepted [(0,true),(4,true)] (by decide)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atX,atY] at reached
  · have reached := accepted [(1,true),(5,false)] (by decide)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x 1 (by decide),y 5 (by decide),atX,atY] at reached
  · have reached := accepted [(2,false),(6,true)] (by decide)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x 2 (by decide),y 6 (by decide),atX,atY] at reached
  · have reached := accepted [(3,false),(7,false)] (by decide)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x 3 (by decide),y 7 (by decide),atX,atY] at reached

private theorem all_tags : HornPair.LinearThree balancedGuarded := by
  constructor
  · have shapes : balancedGuarded.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by
      decide +kernel
    exact fun r used => of_decide_eq_true (List.all_eq_true.mp shapes r used)
  · have supports : balancedGuarded.all (fun r => balancedGuarded.all (fun s =>
        decide (r = s ∨ ((support r) ∩ (support s)).card ≤ 1))) = true := by
      decide +kernel
    intro r hasR s hasS distinct
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp supports r hasR) s hasS)).resolve_left distinct

private theorem in_guarded : [(8,true),(9,true),(10,true)] ∈ guarded := by decide

private theorem in_balanced : guarded ⊆ balancedGuarded := fun _ used => List.mem_append_left _ used

private theorem both_polarities : PureSweep.BothSigns balancedGuarded :=
  PureSweep.both_of_sweep_eq (by decide +kernel)

attribute [local irreducible] balancedGuarded guarded

theorem guard_pair_scheduled : guardPair ∈ seeds balancedGuarded := by
  exact seeds_cover (in_balanced in_guarded) (by decide)
    (by decide : (8,true) ∈ ([(8,true),(9,true),(10,true)] : Clause Nat))
    (by decide : (9,true) ∈ ([(8,true),(9,true),(10,true)] : Clause Nat))
    (by decide : (8 : Nat) ≠ 9)

theorem guard_core_still_wide :
    PureSweep.BothSigns balancedGuarded ∧ learned balancedGuarded = [] ∧
      decidePrepared (stabilize balancedGuarded) = none := by
  have noLearning := learned_empty_linear all_tags
  have same := reduce_of_no_learning noLearning
  have settled := stabilize_of_first_closed
    (show learned (DoublePhases.reduce balancedGuarded) = [] by rw [same]; exact noLearning)
  have bad : balancedGuarded.all (fun r => decide (r.length ≤ 2)) ≠ true := by
    intro checked
    have le := of_decide_eq_true (List.all_eq_true.mp checked _ (in_balanced in_guarded))
    simp at le
  have declines : decidePrepared balancedGuarded = none := by rw [decidePrepared,ite_eq_right bad]
  exact ⟨both_polarities,noLearning,(congrArg decidePrepared (settled.trans same)).trans declines⟩

theorem guard_projection_adds_refutation :
    (inspect ((balancedGuarded,vocabulary balancedGuarded),guardPair)).2.2 = false ∧
    (report ((balancedGuarded,vocabulary balancedGuarded),guardPair)).2.2 = true := by
  refine ⟨linear_phase_no_conflict all_tags _,?_⟩
  let brief := cofactor (guarded,guardPair)
  let full := cofactor (balancedGuarded,guardPair)
  have smaller : brief ⊆ full := Probe.restrict_mono (Probe.restrict_mono in_balanced _ _) _ _
  have starts : [(10,true)] ∈ full :=
    smaller (unit_from_two_falsified (by decide) (by decide) (by decide) in_guarded)
  have available : (10,true) ∈ vocabulary balancedGuarded :=
    List.mem_dedup.mpr (List.mem_flatten.mpr ⟨_,in_balanced in_guarded,by decide⟩)
  have retained : [(10,true)] ⊆ collect (full,vocabulary balancedGuarded) := by
    intro l used
    obtain rfl := List.mem_singleton.mp used
    exact unit_collected available starts
  have lifted := rejects_mono smaller retained shortRefutation
  change (conflict (full,collect (full,vocabulary balancedGuarded)) ||
    rejects (full,collect (full,vocabulary balancedGuarded))) = true
  rw [Bool.or_eq_true]
  exact Or.inr lifted

theorem guard_learns_new_binary :
    pairClause guardPair ∈ upgradedLearned balancedGuarded ∧
    pairClause guardPair ∉ learned balancedGuarded := by
  refine ⟨learned_has_certificate.mpr ⟨guardPair,guard_pair_scheduled,guard_projection_adds_refutation.2,rfl⟩,?_⟩
  rw [guard_core_still_wide.2.1]
  simp

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BinaryConflict
