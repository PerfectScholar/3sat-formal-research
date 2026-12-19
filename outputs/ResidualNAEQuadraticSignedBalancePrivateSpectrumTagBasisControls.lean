import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagBasis
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCoverControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagBasis.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open TagCover.Controls (wide)
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def original : Query := TagCover.query (TagCover.plan 5 wide)

def projected : Query := ([⟨[1,3,5],false⟩],
  [[(1,true),(3,true)],[(1,true),(5,true)],[(3,true),(5,true)]])

def oneClause : CNF Nat := [[(3,true),(5,true)]]

theorem projected_three_signal_equation : AffineRelativeBasis.project original=projected := by
  apply beq_iff_eq.mp
  decide +kernel

theorem raw_three_clauses : rawCompile original=some (oneClause++oneClause++oneClause) := by
  unfold rawCompile
  rw [projected_three_signal_equation]
  decide +kernel

theorem shared_single_clause : compile original=some oneClause := by
  unfold compile
  rw [raw_three_clauses]
  decide +kernel

theorem previous_none : TagCover.solve 5 wide=none := TagCover.Controls.covered_but_wide.2.2.2

theorem new_positive : solve 5 wide=some true := by
  change (TagCover.solve 5 wide).orElse (fun _=>decideCompiled (TagCover.covers wide.2 (TagCover.plan 5 wide).1) original)=some true
  have gate : TagCover.covers wide.2 (TagCover.plan 5 wide).1=true := TagCover.Controls.covered_but_wide.2.1
  have yes : TwoSAT.solve oneClause=true := by decide +kernel
  simp [previous_none,decideCompiled,gate,shared_single_clause,yes]

theorem missing_cover_blocks_positive (q : Query) : decideCompiled false q≠some true := by
  cases h : compile q with
  | none => simp [decideCompiled,h]
  | some f => cases b : TwoSAT.solve f <;> simp [decideCompiled,h,b]

#print axioms projected_three_signal_equation
#print axioms raw_three_clauses
#print axioms shared_single_clause
#print axioms previous_none
#print axioms new_positive
#print axioms missing_cover_blocks_positive

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagBasis.Controls

