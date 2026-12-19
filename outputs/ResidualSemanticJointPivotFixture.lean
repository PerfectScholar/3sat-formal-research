import ResidualSemanticJointPivotSearch
import ResidualMixedPivot

/-! A kernel-checked separation from the full syntactic single/pair fixed point. -/
namespace CanonicalResidual.SemanticJointPivot

open Cslib.Logic.PL

def fixture : CNF Nat :=
  [[(0,true),(1,true),(4,true)],
   [(0,true),(1,true),(5,true)],
   [(0,true),(1,true),(6,true)],
   [(0,true),(1,true),(7,true)],
   [(0,true),(1,false),(2,true)],
   [(0,false),(1,true),(8,true)],
   [(0,false),(1,true),(9,true)],
   [(0,false),(1,true),(10,true)],
   [(0,false),(1,true),(11,true)],
   [(0,false),(1,false),(4,true)],
   [(0,false),(1,false),(5,true)],
   [(0,false),(1,false),(6,true)],
   [(0,false),(1,false),(7,true)],
   [(0,false),(2,true),(3,true)],
   [(0,false),(2,true),(3,false)],
   [(4,false),(9,false),(11,true)],
   [(5,false),(7,true),(8,false)],
   [(6,true),(7,false),(10,false)],
   [(6,false),(8,false),(11,true)],
   [(3,false),(5,false),(10,true)],
   [(2,false),(8,true),(9,false)],
   [(3,false),(7,true),(9,true)],
   [(4,false),(6,false),(7,true)],
   [(3,true),(7,false),(10,false)],
   [(3,true),(7,false),(11,false)],
   [(2,false),(5,true),(6,false)],
   [(4,false),(8,true),(10,false)],
   [(8,false),(9,true),(11,false)],
   [(3,true),(5,true),(6,true)]]

private def phaseA : CNF Nat := [[(4,true)],[(5,true)],[(6,true)],[(7,true)]]
private def phaseB : CNF Nat := [[(2,true)]]
private def phaseC : CNF Nat :=
  [[(8,true)],[(9,true)],[(10,true)],[(11,true)],[(2,true),(3,true)],[(2,true),(3,false)]]
private def phaseD : CNF Nat := phaseA ++ [[(2,true),(3,true)],[(2,true),(3,false)]]

private theorem phases : JointPivot.pool (fixture,(0,1)) = [phaseA,phaseB,phaseC,phaseD] := by decide

private theorem shape (r : Clause Nat) (hr : r ∈ fixture) : r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  have checked : fixture.all (fun q => decide (q.length = 3 ∧ (q.map Prod.fst).Nodup)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem name_bound (v : Nat) (hv : v ∈ fixture.vars) : v < 12 := by
  have checked : fixture.vars.all (fun u => decide (u < 12)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked v hv)

private def allPairsAt (v : Nat) : Bool :=
  (List.range 12).all fun w => (v == w) || !(JointPivot.eligible (fixture,(v,w)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem pair_checks (v : Nat) (small : v < 12) : allPairsAt v = true := by
  interval_cases v <;> decide

private theorem single_checks (v : Nat) (small : v < 12) : WidthFreePivot.eligible (fixture,v) = false := by
  interval_cases v <;> decide

theorem syntactic_fixed : MixedPivot.fixed fixture := by
  constructor
  · rw [WidthFreePivot.pick,List.find?_eq_none]
    intro v hv
    rw [single_checks v (name_bound v hv)]
    decide
  · apply (MixedPivot.pair_none _).mpr
    intro v hv w hw apart
    have checked := List.all_eq_true.mp (pair_checks v (name_bound v hv)) w
      (List.mem_range.mpr (name_bound w hw))
    simpa [apart] using checked

private theorem phase_width (f : CNF Nat) (ok : f.all (fun r => decide (r.length ≤ 2)) = true) : Binary f :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

private theorem refutes {f g : CNF Nat} (a : Nat → Bool) (yes : f.eval a = true) (no : g.eval a = false) :
    ¬ Entails f g := fun h => Bool.false_ne_true (no.symm.trans (h a yes))

private theorem forces_b (a : Nat → Bool) {f : CNF Nat}
    (first : [(2,true),(3,true)] ∈ f) (second : [(2,true),(3,false)] ∈ f) (good : f.eval a = true) :
    phaseB.eval a = true := by
  have a1 := (CNF.eval_eq_true_iff ..).mp good _ first
  have a2 := (CNF.eval_eq_true_iff ..).mp good _ second
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true] at a1 a2
  have b : a 2 = true := by
    by_contra no
    have t := a1.resolve_left no
    have ff := a2.resolve_left no
    exact Bool.false_ne_true (ff.symm.trans t)
  simp [phaseB,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,b]

private theorem pruned_phases : prune (JointPivot.pool (fixture,(0,1))) = [phaseA,phaseB] := by
  let a : Tagged := (phaseA,0)
  let b : Tagged := (phaseB,1)
  let c : Tagged := (phaseC,2)
  let d : Tagged := (phaseD,3)
  have ba : Binary a.1 := phase_width _ (by decide)
  have bb : Binary b.1 := phase_width _ (by decide)
  have bc : Binary c.1 := phase_width _ (by decide)
  have bd : Binary d.1 := phase_width _ (by decide)
  let aModel (v : Nat) := decide (4 ≤ v ∧ v < 8)
  let bModel (v : Nat) := v == 2
  have nonAB : removedBy a b = false := Bool.eq_false_iff.mpr fun yes =>
    refutes aModel (by decide) (by decide) ((removed_iff a b ba bb).mp yes).1
  have nonAC : removedBy a c = false := Bool.eq_false_iff.mpr fun yes =>
    refutes aModel (by decide) (by decide) ((removed_iff a c ba bc).mp yes).1
  have nonAD : removedBy a d = false := Bool.eq_false_iff.mpr fun yes =>
    refutes aModel (by decide) (by decide) ((removed_iff a d ba bd).mp yes).1
  have nonBA : removedBy b a = false := Bool.eq_false_iff.mpr fun yes =>
    refutes bModel (by decide) (by decide) ((removed_iff b a bb ba).mp yes).1
  have nonBC : removedBy b c = false := Bool.eq_false_iff.mpr fun yes =>
    refutes bModel (by decide) (by decide) ((removed_iff b c bb bc).mp yes).1
  have nonBD : removedBy b d = false := Bool.eq_false_iff.mpr fun yes =>
    refutes bModel (by decide) (by decide) ((removed_iff b d bb bd).mp yes).1
  have cutC : removedBy c b = true := (removed_iff c b bc bb).mpr
    ⟨fun m => forces_b m (by decide) (by decide),.inr (by decide)⟩
  have cutD : removedBy d a = true := (removed_iff d a bd ba).mpr
    ⟨fun m h => by
        change (phaseA ++ _ : CNF Nat).eval m = true at h
        rw [CNF.eval_append,Bool.and_eq_true] at h
        exact h.1,
      .inr (by decide)⟩
  have binary : allBinary [phaseA,phaseB,phaseC,phaseD] = true := by decide
  simp only [phases,prune,binary,ite_true]
  change (keepTagged [a,b,c,d]).map Prod.fst = [a.1,b.1]
  simp [keepTagged,removed_irrefl,nonAB,nonAC,nonAD,nonBA,nonBC,nonBD,cutC,cutD]

theorem semantic_advances :
    (∀ r ∈ fixture, r.length = 3 ∧ (r.map Prod.fst).Nodup) ∧ MixedPivot.fixed fixture ∧
      JointPivot.summaryCount (fixture,(0,1)) = 24 ∧ summaryCount (fixture,(0,1)) = 4 ∧
        eligible (fixture,(0,1)) = true ∧ (output (fixture,(0,1))).length = 18 := by
  have oldCount : JointPivot.summaryCount (fixture,(0,1)) = 24 := by decide
  have chosen : select (fixture,(0,1)) = [phaseA,phaseB] := by
    simp only [select,pruned_phases]
    have compare : phaseProduct [phaseA,phaseB] ≤ phaseProduct (JointPivot.prune (JointPivot.pool (fixture,(0,1)))) := by
      change phaseProduct [phaseA,phaseB] ≤ JointPivot.summaryCount (fixture,(0,1))
      rw [oldCount]
      decide
    simp only [compare,ite_true]
  have after : summaryCount (fixture,(0,1)) = 4 := by rw [summaryCount,chosen]; decide
  have localCount : (PairProjection.localRows (fixture,(0,1))).length = 15 := by decide
  have outsideCount : (PairProjection.outsideRows (fixture,(0,1))).length = 14 := by decide
  refine ⟨shape,syntactic_fixed,oldCount,after,decide_eq_true ?_,?_⟩
  · rw [after,localCount]
    decide
  · rw [output_length,after,outsideCount]

theorem semantic_scan_advances : ∃ g : CNF Nat, scan fixture = some g :=
  scan_exists (x := 0) (y := 1) (by decide) (by decide) (by decide) semantic_advances.2.2.2.2.1

end CanonicalResidual.SemanticJointPivot

#print axioms CanonicalResidual.SemanticJointPivot.syntactic_fixed
#print axioms CanonicalResidual.SemanticJointPivot.semantic_advances
#print axioms CanonicalResidual.SemanticJointPivot.semantic_scan_advances
