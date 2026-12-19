import ResidualSameScopeNative
import ResidualChoiceSingleBlockerExamples

namespace CanonicalResidual.SameScopeTrim

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open ProjectionWidth.ChoiceBipartite.SideProjection

def hiddenHorn : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(2,false),(1,true),(0,true)],
    [(0,false),(1,false),(2,true)],[(2,false),(1,false),(0,false)],
    [(0,false),(3,false),(4,true)]]

def revealed : CNF Nat :=
  [[(0,true),(1,true)],[(1,true),(0,true)],[(0,false),(1,false)],[(1,false),(0,false)],
    [(0,false),(3,false),(4,true)]]

theorem two_tables : (cache hiddenHorn).length = 2 ∧ cachedLowered hiddenHorn = revealed := by
  decide +kernel

private theorem old_orientation_misses : Orientation.decideHorn hiddenHorn = none := by
  have no : ¬ Orientation.Renamable hiddenHorn := by
    rintro ⟨m,h⟩
    have yes := (Orientation.checks_exact m hiddenHorn).mpr h
    have clauses := (CNF.eval_eq_true_iff ..).mp yes
    have require (b : Bool) : m 0 = b := by
      have pos : [(0,b),(2,true)] ∈ Orientation.checks hiddenHorn := by cases b <;> decide +kernel
      have neg : [(2,false),(0,b)] ∈ Orientation.checks hiddenHorn := by cases b <;> decide +kernel
      have q := clauses _ pos
      have r := clauses _ neg
      cases z : m 2
      · simpa [Clause.eval_cons,Literal.eval,z] using q
      · simpa [Clause.eval_cons,Literal.eval,z] using r
    exact Bool.noConfusion ((require false).symm.trans (require true))
  have guard : TwoSAT.solve (Orientation.checks hiddenHorn) ≠ true :=
    fun h => no ((Orientation.solve_checks _).mp h)
  simp [Orientation.decideHorn,guard]

private theorem old_binary_misses : PairReadback.terminal hiddenHorn = none := by
  apply PairReadback.terminal_wide_declines (by decide +kernel)
  · decide +kernel
  · decide +kernel

private theorem revealed_binary_misses : PairReadback.terminal revealed = none := by
  decide +kernel

theorem accepts_hiddenHorn :
    PairReadback.terminal hiddenHorn = none ∧ Orientation.decideHorn hiddenHorn = none ∧
      PairReadback.terminal revealed = none ∧ run hiddenHorn = some true := by
  have horn : Orientation.Renamable revealed :=
    ⟨fun v => v == 1,(Orientation.checks_exact _ _).mp (by decide +kernel)⟩
  have model : revealed.Satisfiable := ⟨fun v => v == 1,by decide +kernel⟩
  have hit := (Orientation.decideHorn_spec revealed true).mpr ⟨horn,by simp [model]⟩
  have width : NAE.SharedSelectors.widthCheck hiddenHorn = true := by decide +kernel
  exact ⟨old_binary_misses,old_orientation_misses,revealed_binary_misses,
    by simp [run,width,two_tables.2,endStage,revealed_binary_misses,hit]⟩

theorem compiled_hiddenHorn :
    afterRecover (ProjectionWidth.ChoiceBipartite.SideProjection.project (SingleBlocker.fromThreeSAT hiddenHorn)) =
      some true := by
  have restored : PairReadback.clean (SingleBlocker.normalize hiddenHorn) = hiddenHorn := by
    decide +kernel
  simp only [afterRecover,PairReadback.recover_compiled,restored,Option.bind_some,
    accepts_hiddenHorn.2.2.2]

def nae : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

theorem nae_declines : cachedLowered nae = nae ∧ run nae = none := by
  have fixed : cachedLowered nae = nae := by decide +kernel
  have width : NAE.SharedSelectors.widthCheck nae = true := by decide +kernel
  refine ⟨fixed,?_⟩
  simp only [run,width,ite_true,fixed]
  decide +kernel

end CanonicalResidual.SameScopeTrim
