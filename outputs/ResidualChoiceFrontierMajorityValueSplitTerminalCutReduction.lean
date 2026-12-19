import ResidualChoiceFrontierMajorityValueSplitTerminalCutNative
import ResidualChoiceFrontierMajorityValueSplitSignedSharingReductionNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open SignedSharing (Form plant plant_poly separated_source_iff encForm)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encQuery := encPair encForm (encPair encNat encNat)

def queryOf (f : CNF Nat) : Query := if EUThreeSAT.syntaxCheck f then (plant f,1,0) else ([],0,0)

theorem queryOf_exact (f : CNF Nat) : Pinned (queryOf f) ↔ f ∈ NAEEUThreeSAT := by
  by_cases good : EUThreeSAT.syntaxCheck f = true
  · have wd := (EUThreeSAT.syntaxCheck_iff f).mp good
    rw [queryOf,ite_eq_left good]
    change (∃ b,SignedSharing.Source (plant f) b ∧ b 1 = true ∧ b 0 = false) ↔
      f.IsExactThreeDistinct ∧ f.NAESatisfiable
    rw [and_iff_right wd,← separated_source_iff wd]
    exact exists_congr (fun _ => by tauto)
  · have wd : ¬ f.IsExactThreeDistinct := fun h => good ((EUThreeSAT.syntaxCheck_iff f).mpr h)
    simp [queryOf,good,Pinned,NAEEUThreeSAT,wd]

theorem queryOf_poly : ComputableInPolyTime queryOf encCNF encQuery :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (plant_poly.prod (const (1,0))) (const ([],0,0))

def PinnedProblem : Set Query := {q | Pinned q}

theorem pinned_reduction : PolyTimeReducible encCNF encQuery NAEEUThreeSAT PinnedProblem :=
  ⟨queryOf,queryOf_poly,fun f => (queryOf_exact f).symm⟩

theorem pinned_npHard : NPHard encQuery PinnedProblem := NAEEUThreeSAT_npComplete.2.trans pinned_reduction

theorem P_eq_NP_of_pinned_solver (solve : Query → Bool) (native : ComputableInPolyTime solve encQuery encBool)
    (spec : ∀ q,solve q = true ↔ Pinned q) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : PinnedProblem ∈ P encQuery := ⟨solve,native,fun q => (spec q).symm⟩
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P (pinned_reduction.mem_P inP) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
