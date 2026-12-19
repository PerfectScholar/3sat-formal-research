import ResidualSameScopeBinaryClosureSolve
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness
import ResidualSinglePivotSemanticHardnessControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure

open Cslib.Logic.PL

set_option maxRecDepth 12500
set_option maxHeartbeats 6500000

def relay : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(1,false),(3,true),(4,true)],[(0,false)],[(2,false)],[(3,false)]]

def shutRelay : CNF Nat := relay ++ [[(4,false)]]

theorem relay_initial_binary_allows_false_word :
    (scaffold (tables relay)).eval (fun _ => false) = true ∧
      ¬ Holds (tables relay) (fun _ => false) := by
  have small : ∀ r ∈ relay,r.length ≤ 3 := by
    have checked : NAE.SharedSelectors.widthCheck relay = true := by decide +kernel
    simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using checked
  exact ⟨by decide +kernel,fun model =>
    Bool.false_ne_true ((show relay.eval (fun _ => false) = false by decide +kernel).symm.trans
      ((tables_exact small _).mp model))⟩

theorem relays_have_opposite_sat : relay.Satisfiable ∧ ¬ shutRelay.Satisfiable := by
  refine ⟨⟨fun v => v == 1 || v == 4,by decide +kernel⟩,?_⟩
  rintro ⟨a,model⟩
  have each := (CNF.eval_eq_true_iff ..).mp model
  have pin (n : Nat) (used : [(n,false)] ∈ shutRelay) : a n = false := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff] using each _ used
  have first := each [(0,true),(1,true),(2,true)] (by decide)
  have second := each [(1,false),(3,true),(4,true)] (by decide)
  have on : a 1 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,pin 0 (by decide),pin 2 (by decide)]
      using first
  have off : a 1 = false := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,pin 3 (by decide),pin 4 (by decide)]
      using second
  exact Bool.false_ne_true (off.symm.trans on)

theorem recovered_cube_and_missing_corner :
    runRecovered (PairEraseSemantic.guarded PairEraseSemantic.emptyCube) = some false ∧
      SinglePivotSemantic.recover (PairEraseSemantic.guarded SinglePivotSemantic.missing) =
        some SinglePivotSemantic.missing := by
  decide +kernel

private def fanoMissing : CNF Nat := NAE.fano.drop 2

private theorem fano_scaffolds_empty :
    scaffold (tables NAE.fano) = [] ∧ scaffold (tables fanoMissing) = [] := by
  decide +kernel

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

theorem fano_and_missing_edge_are_fixed :
    step (tables NAE.fano) = tables NAE.fano ∧
      step (tables fanoMissing) = tables fanoMissing :=
  ⟨step_of_empty_scaffold fano_scaffolds_empty.1,step_of_empty_scaffold fano_scaffolds_empty.2⟩

private theorem decline_of_empty_scaffold {f : CNF Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) (empty : scaffold (tables f) = [])
    (bad : f.eval (fun _ => false) = false) : solveClosed (tables f) = none := by
  have live : Cslib.Complexity.TwoSAT.solve (scaffold (tables f)) = true := by
    rw [empty]
    decide +kernel
  have no : covered (scaffold (tables f)) (tables f) ≠ true := by
    intro yes
    have all := (covered_exact (scaffold_width _) (tables_small width)).mp yes
    have source := all (fun _ => false) (by rw [empty]; rfl)
    exact Bool.false_ne_true (bad.symm.trans ((tables_exact width _).mp source))
  simp [solveClosed,fastTwo_same,live,no]

private theorem fano_stage_declines :
    solveClosed (tables NAE.fano) = none ∧ solveClosed (tables fanoMissing) = none := by
  have width (f : CNF Nat) (hit : NAE.SharedSelectors.widthCheck f = true) :
      ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using hit
  exact ⟨decline_of_empty_scaffold (width _ (by decide +kernel)) fano_scaffolds_empty.1 (by decide +kernel),
    decline_of_empty_scaffold (width _ (by decide +kernel)) fano_scaffolds_empty.2 (by decide +kernel)⟩

theorem fano_same_binary_status_opposite_sat :
    run NAE.fano = none ∧ run fanoMissing = none ∧
      ¬ NAE.fano.Satisfiable ∧ fanoMissing.Satisfiable := by
  have widths : NAE.SharedSelectors.widthCheck NAE.fano = true ∧
      NAE.SharedSelectors.widthCheck fanoMissing = true := by decide +kernel
  have sameFull : close (tables NAE.fano) = tables NAE.fano :=
    Function.iterate_fixed fano_and_missing_edge_are_fixed.1 _
  have sameSmall : close (tables fanoMissing) = tables fanoMissing :=
    Function.iterate_fixed fano_and_missing_edge_are_fixed.2 _
  refine ⟨by simp [run,widths.1,sameFull,fano_stage_declines.1],
    by simp [run,widths.2,sameSmall,fano_stage_declines.2],
    ?_,⟨fun n => n == 1 || n == 2 || n == 3,by decide +kernel⟩⟩
  exact CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable

end CanonicalResidual.SameScopeTrim.BinaryClosure

