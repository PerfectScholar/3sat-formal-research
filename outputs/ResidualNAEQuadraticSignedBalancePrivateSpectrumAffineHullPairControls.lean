import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPairBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def first : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])
def second : TallyRow := ([(0,1),(1,1),(2,-1)],[-1,1])
def bank : TallyState := ([],[first,second])
def relational : Eqn := ⟨[0,1],true⟩

theorem pair_relation (a : Nat→Bool) :
    (Direction.Holds a first ∧ Direction.Holds a second)↔relational.Holds a := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [first,second,relational,Direction.Holds,Gram.read,Gram.entryValue,Gram.spinVal,AffineEquation.Holds,h0,h1,h2] <;> rfl

theorem both_local_empty : (Shared.summary 3 first).1=[] ∧ (Shared.summary 3 second).1=[] := by decide +kernel

theorem old_tag_misses : CanonicalResidual.PhaseJoin.AffineWidthTwo.implies
    (JointShadow.pairShadow 3 first second,relational)=false := by decide +kernel

theorem packed_vector : (pack 3 first second).1=[(0,5),(1,5),(2,-3)] := by decide +kernel

theorem learned_relation : constraints 3 first second=[relational] := by decide +kernel

theorem bank_pairs : CliqueBalance.pairs bank.2=[(first,second)] := rfl

theorem strengthened : strengthen 3 bank=(constraints 3 first second,bank.2) := by
  rw [strengthen,pairBoard,bank_pairs]
  rfl

theorem pair_ready : Period.QuotientBank.ready
    (Shared.reports 1 (Shared.background (strengthen 3 bank).1 (Shared.plans 3 (strengthen 3 bank)))
      (Shared.plans 3 (strengthen 3 bank)))=true := by
  rw [strengthened,learned_relation]
  decide +kernel

theorem pair_positive : solvePair 1 3 bank=some true := by
  rw [solvePair,strengthened,learned_relation]
  decide +kernel

#print axioms pair_relation
#print axioms both_local_empty
#print axioms old_tag_misses
#print axioms packed_vector
#print axioms learned_relation
#print axioms pair_ready
#print axioms pair_positive

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair.Controls
