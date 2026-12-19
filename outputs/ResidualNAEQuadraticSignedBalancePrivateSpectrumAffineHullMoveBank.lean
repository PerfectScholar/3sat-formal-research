import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullMove

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 1800000

def skip (r q : TallyRow) : Bool := !(names r q).isEmpty && check r q

def constraints (cap : Nat) (r q : TallyRow) : Equations :=
  if skip r q then [] else Pair.constraints cap r q

theorem skip_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (yes : skip r q=true) : Pair.constraints cap r q=[] := by
  obtain ⟨live,complete⟩ := Bool.and_eq_true_iff.mp yes
  apply check_no_constraints cap r q rv qv
  · intro eq
    simp [eq] at live
  · exact complete

theorem constraints_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q) :
    constraints cap r q=Pair.constraints cap r q := by
  cases h : skip r q with
  | false => simp [constraints,h]
  | true => simp [constraints,h,skip_exact cap r q rv qv h]

def board (cap : Nat) (s : TallyState) : Equations :=
  (CliqueBalance.pairs s.2).flatMap fun p=>constraints cap p.1 p.2

theorem board_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) : board cap s=Pair.pairBoard cap s := by
  unfold board Pair.pairBoard
  apply List.flatMap_congr
  intro p pm
  have mem := JointShadow.pair_members s.2 p pm
  exact constraints_exact cap p.1 p.2 (valid p.1 mem.1) (valid p.2 mem.2)

def strengthen (cap : Nat) (s : TallyState) : TallyState := (s.1++board cap s,s.2)

theorem strengthen_same (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    strengthen cap s=Pair.strengthen cap s := by
  unfold strengthen Pair.strengthen
  rw [board_exact cap s valid]

def solvePair (k cap : Nat) (s : TallyState) : Option Bool := Shared.solve k cap (strengthen cap s)

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (solvePair k cap s).orElse (fun _=>Shared.solve k cap s)

theorem solve_same (k cap : Nat) (s : TallyState) (valid : ValidState cap s) : solve k cap s=Pair.solve k cap s := by
  unfold solve Pair.solve solvePair Pair.solvePair
  rw [strengthen_same cap s valid]

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool) (hit : solve k cap s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  Pair.solve_exact k cap s valid b ((solve_same k cap s valid) ▸ hit)

#print axioms skip_exact
#print axioms board_exact
#print axioms strengthen_same
#print axioms solve_same
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move
