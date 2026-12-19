import ResidualSignedPacketClosure
import ResidualSignedPacketNative
import ResidualSemanticSupportBinaryQuotientNative

namespace CanonicalResidual.SignedPacket.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1000000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev E := ParityReach.encEdges

theorem setup_poly : ComputableInPolyTime setup C C :=
  sweep_poly.comp BinaryQuotient.prepare_poly

theorem advance_poly : ComputableInPolyTime advance C C := by
  let gate := (listIsEmpty' ParityReach.encEdge).comp (snd C E)
  let shorten := sweep_poly.comp (fst C E)
  apply ((gate.ite shorten BinaryQuotient.contract_poly).comp (id'.prod BinaryQuotient.edges_poly)).of_enc_eq
  intro f
  rfl

theorem rank_poly : ComputableInPolyTime rank C encUnary := by
  let countLits := (length_list BatchBinary.encLit).comp (flatten BatchBinary.encLit)
  exact (unary_add' SignedSaturation.count_poly countLits).of_enc_eq (fun f => by
    simp only [rank,CNF.vars,Function.comp_apply,List.length_map])

private def stateCap (f : CNF Nat) : Nat :=
  let n := (C f).length
  (4*n+2)*n+n

private theorem cap_poly : PolyBounded (fun f => (C f).length) stateCap :=
  ((PolyBounded.const 4 |>.mul .self).add (.const 2) |>.mul .self).add .self

theorem finish_poly : ComputableInPolyTime finish C C := by
  exact (iterate_spec rank_poly setup_poly advance_poly (fun f _ g => HornPair.RoundBound f g)
    (fun f => (quotient_bound f).trans (sweep_bound _))
    (fun _ _ _ _ h => h.trans (advance_bound _)) cap_poly
    (fun _ _ _ _ h => HornPair.formula_encoding_bound h)).1

def solve (f : CNF Nat) : Option Bool := decideNarrow (finish f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  (decideNarrow_exact hit).trans (finish_sat f)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := decideNarrow_poly.comp finish_poly

theorem extends_single_pass {f : CNF Nat} {b : Bool}
    (hit : SignedPacket.solve (BinaryQuotient.prepare f) = some b) : solve f = some b := by
  have width : ClauseMinimum.narrow (finish f) = true :=
    (ClauseMinimum.narrow_exact _).mpr (finish_width (decideNarrow_width hit))
  have new : solve f = some (TwoSAT.solve (finish f)) := by simp [solve,decideNarrow,width]
  have agreement : TwoSAT.solve (finish f) = true ↔ b = true :=
    (solve_exact new).trans (((SignedPacket.solve_exact hit).trans (BinaryQuotient.prepare_sat f)).symm)
  exact new.trans (congrArg some (Bool.eq_iff_iff.mpr agreement))

def solvePinned : CNF Nat × Row → Option Bool := LinearTwoPinMinimum.AnchoredChain.afterUnit solve

theorem solvePinned_exact {f : CNF Nat} {ps : Row} {b : Bool} (hit : solvePinned (f,ps) = some b) :
    b = true ↔ (f.restrictList ps).Satisfiable :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_exact (fun h => solve_exact h) hit

theorem solvePinned_poly : ComputableInPolyTime solvePinned (encPair C BatchBinary.encRow) (encOption B) :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_poly solve_poly

end CanonicalResidual.SignedPacket.Closure
