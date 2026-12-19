import ResidualAffineCoverClosureGreatest
import ResidualAffineCoverEnvelopeControls
import ResidualPairEraseSemanticHardnessControls

namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query)

set_option maxRecDepth 14500
set_option maxHeartbeats 8300000

def side (v : Nat) (bit : Bool) : Equations :=
  [⟨[0],true⟩,⟨[v],bit⟩]

def cascade (bit : Bool) : Query :=
  ([],[[⟨[0],false⟩],side 1 false,side 1 bit,side 2 false,side 2 bit,
    [⟨[1],false⟩,⟨[2],true⟩],[⟨[1],true⟩,⟨[2],false⟩]])

theorem both_cascades_stall_in_the_previous_leaf_scan :
    AffineCoverLeaf.leaf (cascade false) = none ∧ AffineCoverLeaf.leaf (cascade true) = none ∧
      AffineCoverEnvelope.crossing (cascade false) (AffineCoverEnvelope.interior (cascade false) []) = true ∧
      AffineCoverEnvelope.crossing (cascade true) (AffineCoverEnvelope.interior (cascade true) []) = true := by
  decide +kernel

theorem both_cascades_close_with_opposite_boards :
    (advance (cascade false)).2.length = 6 ∧ (advance (cascade true)).2.length = 6 ∧
      (close (cascade false)).2 = [] ∧ (close (cascade true)).2 = [] ∧
      XORSAT.solve (close (cascade false)).1 = true ∧ XORSAT.solve (close (cascade true)).1 = false := by
  decide +kernel

theorem both_cascades_have_opposite_truth : AffineCoverLeaf.SAT (cascade false) ∧ ¬ AffineCoverLeaf.SAT (cascade true) := by
  have measured := both_cascades_close_with_opposite_boards
  have live := (XORSAT.solve_eq_true_iff _).mp measured.2.2.2.2.1
  obtain ⟨a,ha⟩ := live
  constructor
  · exact ⟨a,(close_exact _ _).mp ⟨ha,by simp [measured.2.2.1]⟩⟩
  · rintro ⟨b,hb⟩
    have on := ((close_exact _ _).mpr hb).1
    exact Bool.false_ne_true (measured.2.2.2.2.2.symm.trans
      ((XORSAT.solve_eq_true_iff _).mpr ⟨b,on⟩))

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

def cube (f : CNF Nat) : Query := ([],familyEncode f)

theorem opposite_cubes_reach_stable_boards_immediately :
    pick (cube PairEraseSemantic.emptyCube) = none ∧
      pick (cube PairEraseSemantic.liveCube) = none ∧
      ¬ AffineCoverLeaf.SAT (cube PairEraseSemantic.emptyCube) ∧ AffineCoverLeaf.SAT (cube PairEraseSemantic.liveCube) := by
  have classify (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
      AffineCoverLeaf.SAT (cube f) ↔ f.Satisfiable := by
    have same : AffineCoverLeaf.SAT (cube f) ↔
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat (familyEncode f) := by
      simp [cube,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids]
    exact same.trans
      (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat shape)
  exact ⟨by decide +kernel,by decide +kernel,
    fun no => PairEraseSemantic.emptyCube_unsat ((classify _ PairEraseSemantic.emptyCube_width).mp no),
    (classify _ PairEraseSemantic.liveCube_width).mpr PairEraseSemantic.liveCube_sat⟩

end CanonicalResidual.PhaseJoin.AffineCoverClosure

