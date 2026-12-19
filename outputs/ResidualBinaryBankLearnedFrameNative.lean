import ResidualBinaryBankLearnedFrame
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative
import ResidualCNFParityEliminationMatchingSignedQuotientNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (learned_poly)

set_option maxHeartbeats 1300000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev X := encInput
private abbrev P := encPair encNat encNat
private abbrev K := encPair X C
private abbrev B := encBool
private abbrev O := encOption C
private abbrev Y := encOption B

theorem frame_poly : ComputableInPolyTime Outside.frame X C := by
  let exterior := PairProjection.outsideRows_poly
  let binary := filter (unary_le' (length_list BatchBinary.encLit) (const 2))
  exact listAppend' (binary.comp exterior) (learned_poly.comp exterior)

theorem banks_poly : ComputableInPolyTime banks X (encList C) := by
  let left := fst C (encList C)
  let args := encPair C (encList C)
  let grow := mapWithInput (f := fun (p : CNF Nat × Banks) g => p.1 ++ g) (snd C (encList C))
    (listAppend' (left.comp (fst args C)) (snd args C))
  exact grow.comp (frame_poly.prod JointPivot.pool_poly)

private theorem kept_poly : ComputableInPolyTime (fun p : Input × CNF Nat => kept p.1 p.2) K C := by
  let args := fst K R
  let clause := snd K R
  let unit := cons' (encA := R) clause (const (encOut := C) [])
  let test := bool_not.comp (JointPivot.implies_poly.comp (args.snd'.prod unit))
  exact filterWithInput (test := fun (p : Input × CNF Nat) r => !JointPivot.implies (p.2,[r]))
    (PairProjection.outsideRows_poly.comp (fst X C)) test

theorem finish_poly : ComputableInPolyTime (fun p : Input × CNF Nat => finish p.1 p.2) K C :=
  (AutarkyProfile.dedup_poly R).comp (listAppend' (snd X C) kept_poly)

theorem tryProject_poly : ComputableInPolyTime tryProject X O := by
  let check := (computableInPolyTime_all_length_le 3).comp (fst C P)
  let make := optionMapWithInput (f := finish) (summary_poly.comp banks_poly) finish_poly
  exact check.ite make (const none)

theorem decideAt_poly : ComputableInPolyTime decideAt X Y := by
  let compute := optionElimWithInput (body := fun (_ : Input) g => TwoTerminal.finishBinary g)
    tryProject_poly (const (encOut := Y) none) (TwoTerminal.finishBinary_poly.comp (snd X C))
  exact compute.of_enc_eq (fun p => by unfold decideAt; cases tryProject p <;> rfl)

def scan (f : CNF Nat) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? (fun p => decideAt (f,p))

theorem scan_exact {f : CNF Nat} {b : Bool} (hit : scan f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,p,_,_,result,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideAt_exact result

theorem scan_covers {f : CNF Nat} {p : Nat × Nat} {b : Bool}
    (used : p ∈ PairUniversalErase.pairs f) (hit : decideAt (f,p) = some b) :
    scan f = some b := by
  cases result : scan f with
  | none =>
    unfold scan at result
    have absent := List.findSome?_eq_none_iff.mp result p used
    rw [hit] at absent
    contradiction
  | some answer =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((scan_exact result).trans (decideAt_exact hit).symm))

theorem scan_poly : ComputableInPolyTime scan C Y :=
  findSome_poly (offer := fun f p => decideAt (f,p)) PairUniversalErase.pairs_poly decideAt_poly

def solve (f : CNF Nat) : Option Bool := (TwoTerminal.finishBinary f).orElse fun _ => scan f

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : TwoTerminal.finishBinary f with
  | none => exact scan_exact (by simpa [solve,first] using hit)
  | some _ => exact TwoTerminal.finishBinary_sound (by simpa [solve,first] using hit)

theorem solve_poly : ComputableInPolyTime solve C Y :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly TwoTerminal.finishBinary_poly scan_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1300000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

def probeLearnedFrame (f : ParityCNF) : Option Bool := (reduce f).bind LearnedFrame.solve

theorem probeLearnedFrame_exact {f : ParityCNF} {b : Bool} (hit : probeLearnedFrame f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨out,ready,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.solve_exact answer).trans (reduce_exact ready)

theorem probeLearnedFrame_poly : ComputableInPolyTime probeLearnedFrame encParityCNF (encOption encBool) := by
  let compute := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.solve_poly.comp (snd encParityCNF encCNF))
  exact compute.of_enc_eq (fun f => by unfold probeLearnedFrame; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
