import ResidualSameScopeBinaryBoundarySolve
import ResidualSameScopeBinaryLeafControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 14000
set_option maxHeartbeats 9300000

def splitCycle : CNF Nat := Leaf.nae [1,2,4] ++ Leaf.nae [2,3,5] ++ Leaf.nae [3,1,6]

private theorem step_of_empty_scaffold {ts : Tables} (empty : scaffold ts = []) : step ts = ts := by
  calc
    step ts = ts.map id := by
      apply List.map_congr_left
      intro t _
      apply Prod.ext
      · rfl
      · apply List.filter_eq_self.mpr
        intro w _
        exact (probe_exact (scaffold_width ts) t w).mpr ⟨value t.1 w,by rw [empty]; rfl,fun _ _ => rfl⟩
    _ = ts := List.map_id _

private theorem leaf_unchanged {ts : Tables} (none : Leaf.pick ts = none) : Leaf.peel ts = ts := by
  have fixed : Leaf.prune ts = ts := by simp [Leaf.prune,none]
  exact Function.iterate_fixed fixed _

private theorem decline_of_empty_scaffold {f : CNF Nat}
    (checked : NAE.SharedSelectors.widthCheck f = true) (empty : scaffold (tables f) = [])
    (bad : f.eval (fun _ => false) = false) : solveClosed (tables f) = none := by
  have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using checked
  have live : TwoSAT.solve (scaffold (tables f)) = true := by
    rw [empty]
    decide +kernel
  have no : covered (scaffold (tables f)) (tables f) ≠ true := by
    intro yes
    have all := (covered_exact (scaffold_width _) (tables_small width)).mp yes
    have source := all (fun _ => false) (by rw [empty]; rfl)
    exact Bool.false_ne_true (bad.symm.trans ((tables_exact width _).mp source))
  simp [solveClosed,fastTwo_same,live,no]

private theorem old_leaf_declines {ts : Tables} (no : solveClosed ts = none)
    (live : Leaf.dead ts = false) (fixed : Leaf.pick ts = none) : Leaf.solvePrepared ts = none := by
  simp [Leaf.solvePrepared,live,leaf_unchanged fixed,no]

theorem split_cycle_resolved_before_closure :
    Leaf.run splitCycle = none ∧
      ((reduce (tables splitCycle)).map fun t => t.1.length) = [2,2,2] ∧ run splitCycle = some true := by
  have checked : NAE.SharedSelectors.widthCheck splitCycle = true := by decide +kernel
  have empty : scaffold (tables splitCycle) = [] := by decide +kernel
  have unchanged : close (tables splitCycle) = tables splitCycle :=
    Function.iterate_fixed (step_of_empty_scaffold empty) _
  have old := decline_of_empty_scaffold checked empty (by decide +kernel)
  have answer : solveClosed (reduce (tables splitCycle)) = some true := by decide +kernel
  exact ⟨by simp [Leaf.run,checked,unchanged,old_leaf_declines old (by decide +kernel) (by decide +kernel)],
    by decide +kernel,by simp [run,checked,solvePrepared,answer]⟩

theorem guarded_split_cycle_resolved :
    runRecovered (PairEraseSemantic.guarded splitCycle) = some true := by
  have well : splitCycle.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  simp [runRecovered,SinglePivotSemantic.recover_image well,split_cycle_resolved_before_closure.2.2]

def tied : Table := ([1,2,3],[[false,false,false],[true,true,true]])

def opposite : Tables := [([1],[[true]]),([2],[[false]])]

theorem split_boundary_cannot_be_dropped :
    summary opposite tied = ([1,2],[[false,false],[true,true]]) ∧
      Holds (Leaf.strip (tied :: opposite) tied) (fun v => v == 1) ∧
      solveClosed (reduce (tied :: opposite)) = some false := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  intro t ht
  have h : t ∈ opposite := by simpa [tied,opposite,Leaf.strip] using ht
  rcases (show t = ([1],[[true]]) ∨ t = ([2],[[false]]) by simpa [opposite] using h) with rfl | rfl
  · exact ⟨[true],by simp,by intro n hn; simp at hn; subst n; rfl⟩
  · exact ⟨[false],by simp,by intro n hn; simp at hn; subst n; rfl⟩

private theorem stalled_no_answer {f : CNF Nat} (checked : NAE.SharedSelectors.widthCheck f = true)
    (empty : scaffold (tables f) = []) (old : solveClosed (tables f) = none)
    (live : Leaf.dead (tables f) = false) (noLeaf : Leaf.pick (tables f) = none)
    (noShrink : pick (tables f) = none) : reduce (tables f) = tables f ∧ run f = none := by
  have fixed : advance (tables f) = tables f := by simp [advance,noShrink]
  have same : reduce (tables f) = tables f := Function.iterate_fixed fixed _
  have unchanged : close (tables f) = tables f := Function.iterate_fixed (step_of_empty_scaffold empty) _
  exact ⟨same,by simp [run,checked,solvePrepared,same,old,unchanged,old_leaf_declines old live noLeaf]⟩

theorem fano_pair_retains_all_ternary_boundaries :
    reduce (tables NAE.fano) = tables NAE.fano ∧ reduce (tables Leaf.almostFano) = tables Leaf.almostFano ∧
      run NAE.fano = none ∧ run Leaf.almostFano = none ∧
      ¬ NAE.fano.Satisfiable ∧ Leaf.almostFano.Satisfiable := by
  have width₁ : NAE.SharedSelectors.widthCheck NAE.fano = true := by decide +kernel
  have width₂ : NAE.SharedSelectors.widthCheck Leaf.almostFano = true := by decide +kernel
  have empty₁ : scaffold (tables NAE.fano) = [] := by decide +kernel
  have empty₂ : scaffold (tables Leaf.almostFano) = [] := by decide +kernel
  have first := stalled_no_answer width₁ empty₁
    (decline_of_empty_scaffold width₁ empty₁ (by decide +kernel)) (by decide +kernel)
    Leaf.cyclic_cores_survive_pendant_removal.2.2.1 (by decide +kernel)
  have second := stalled_no_answer width₂ empty₂
    (decline_of_empty_scaffold width₂ empty₂ (by decide +kernel)) (by decide +kernel)
    Leaf.cyclic_cores_survive_pendant_removal.2.2.2 (by decide +kernel)
  exact ⟨first.1,second.1,first.2,second.2,fano_same_binary_status_opposite_sat.2.2⟩

end CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

