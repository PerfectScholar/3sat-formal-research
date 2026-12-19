import ResidualSameScopeBinaryLeafSolve
import ResidualSameScopeBinaryClosureControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def nae (ns : Names) : CNF Nat := [ns.map (·,true),ns.map (·,false)]

def chain : CNF Nat := nae [1,2,3] ++ nae [2,3,4] ++ nae [3,4,5]

def pendant : CNF Nat := nae [1,8,9]

def almostFano : CNF Nat := NAE.fano.drop 2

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

theorem chain_resolved_at_binary_fixed_point :
    BinaryClosure.run chain = none ∧ peel (close (tables chain)) = [] ∧ run chain = some true := by
  have empty : scaffold (tables chain) = [] := by decide +kernel
  have same : close (tables chain) = tables chain :=
    Function.iterate_fixed (step_of_empty_scaffold empty) _
  have checked : NAE.SharedSelectors.widthCheck chain = true := by decide +kernel
  have removed : peel (tables chain) = [] := by decide +kernel
  have live : dead (tables chain) = false := by decide +kernel
  have accepts : solveClosed [] = some true := by decide +kernel
  exact ⟨by simp [BinaryClosure.run,checked,same,decline_of_empty_scaffold checked empty (by decide +kernel)],
    by simpa only [same] using removed,
    by simp [run,checked,same,solvePrepared,live,removed,accepts]⟩

theorem recovered_chain_is_resolved :
    runRecovered (PairEraseSemantic.guarded chain) = some true := by
  have well : chain.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  simp [runRecovered,SinglePivotSemantic.recover_image well,chain_resolved_at_binary_fixed_point.2.2]

theorem cyclic_cores_survive_pendant_removal :
    peel (close (tables (NAE.fano ++ pendant))) = tables NAE.fano ∧
      peel (close (tables (almostFano ++ pendant))) = tables almostFano ∧
      pick (tables NAE.fano) = none ∧ pick (tables almostFano) = none := by
  have all : scaffold (tables (NAE.fano ++ pendant)) = [] := by decide +kernel
  have smaller : scaffold (tables (almostFano ++ pendant)) = [] := by decide +kernel
  have fullFixed : close (tables (NAE.fano ++ pendant)) = tables (NAE.fano ++ pendant) :=
    Function.iterate_fixed (step_of_empty_scaffold all) _
  have smallFixed : close (tables (almostFano ++ pendant)) = tables (almostFano ++ pendant) :=
    Function.iterate_fixed (step_of_empty_scaffold smaller) _
  rw [fullFixed,smallFixed]
  decide +kernel

private theorem with_pendant_declines {f g : CNF Nat} (checked : NAE.SharedSelectors.widthCheck f = true)
    (empty : scaffold (tables f) = []) (live : dead (tables f) = false)
    (sameCore : peel (close (tables f)) = tables g)
    (outerNo : solveClosed (tables f) = none) (innerNo : solveClosed (tables g) = none) :
    run f = none := by
  have same : close (tables f) = tables f := Function.iterate_fixed (step_of_empty_scaffold empty) _
  rw [same] at sameCore
  simp [run,checked,same,solvePrepared,live,sameCore,outerNo,innerNo]

theorem cyclic_cores_with_pendant_have_opposite_sat :
    run (NAE.fano ++ pendant) = none ∧ run (almostFano ++ pendant) = none ∧
      ¬ (NAE.fano ++ pendant).Satisfiable ∧ (almostFano ++ pendant).Satisfiable := by
  have checked₁ : NAE.SharedSelectors.widthCheck (NAE.fano ++ pendant) = true := by decide +kernel
  have checked₂ : NAE.SharedSelectors.widthCheck (almostFano ++ pendant) = true := by decide +kernel
  have empty₁ : scaffold (tables (NAE.fano ++ pendant)) = [] := by decide +kernel
  have empty₂ : scaffold (tables (almostFano ++ pendant)) = [] := by decide +kernel
  have decline₁ := decline_of_empty_scaffold checked₁ empty₁ (by decide +kernel)
  have decline₂ := decline_of_empty_scaffold checked₂ empty₂ (by decide +kernel)
  refine ⟨with_pendant_declines checked₁ empty₁ (by decide +kernel) cyclic_cores_survive_pendant_removal.1
      decline₁ (decline_of_empty_scaffold (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    with_pendant_declines checked₂ empty₂ (by decide +kernel) cyclic_cores_survive_pendant_removal.2.1
      decline₂ (decline_of_empty_scaffold (by decide +kernel) (by decide +kernel) (by decide +kernel)),?_,?_⟩
  · rintro ⟨a,model⟩
    apply CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r used => ?_⟩
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_left pendant used)
  · exact ⟨fun n => n == 1 || n == 2 || n == 3,by decide +kernel⟩

theorem split_overlap_is_not_anchored :
    let t : Table := ([1,2,3],[])
    let rest : Tables := [([1,4,5],[]),([2,6,7],[])]
    sharedNames rest t = [1,2] ∧ removable rest t = false := by
  decide +kernel

end CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

