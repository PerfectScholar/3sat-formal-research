import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Form encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Q := encPair encForm E

theorem combined_row_count (n : Nat) : (combined n).1.length = 3*n+2 := by
  simp [combined,extras,Dominance.Checkpoint.input_row_count]

theorem combined_poly : ComputableInPolyTime combined U Q := by
  have a : ComputableInPolyTime firstExtra U N :=
    binary_add' (binary_mul' (const 5) unary_to_binary) (const 2)
  have b : ComputableInPolyTime secondExtra U N := binary_add' a (const 1)
  have tail : ComputableInPolyTime (fun n => (extras n).1) U encForm :=
    cons' ((const (encOut := N) 0).prod (a.prod b))
      (cons' ((const (encOut := N) 1).prod (a.prod b)) (const ([] : Form)))
  let original := Dominance.Checkpoint.input_poly.fst'
  exact (listAppend' original tail).prod (const (encOut := E) (0,1))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
