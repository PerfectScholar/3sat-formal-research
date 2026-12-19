import ResidualImplicationSyndromeScaffoldModNineProjection
import ResidualImplicationSyndromeScaffoldModNineNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple)
open Differences (Entry)
open ModThreeDense.Signatures (Trace encTrace)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1450000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Ts := encList (encPair N (encPair N N))
private abbrev DI := ModThreeDense.encInput
private abbrev Bank := encList (encPair N ModThreeDense.encRow)

theorem bank_poly : ComputableInPolyTime bank C (encOption Bank) := by
  let projected := ModNineDense.Projection.project_poly.comp compile9_poly
  let context := encPair Ts DI
  let prepared := ModThreeDense.Signatures.prepare_poly.comp (snd Ts DI)
  let vals := collectColumns_poly.comp (fst context encTrace).fst'
  let trace := snd context encTrace
  let entries := Differences.entries_poly.comp (vals.prod trace)
  let read := optionMapWithInput
    (f := fun (p : List Triple × ModThreeDense.Input) ps => Differences.entries (columns p.1) ps)
    prepared entries
  let extract := optionElimWithInput (body := fun (ts : List Triple) q =>
      (ModThreeDense.Signatures.prepare q).map (Differences.entries (columns ts)))
    projected (const (encOut := encOption Bank) none) read
  refine (extract.comp recover_poly).of_enc_eq ?_
  intro f
  unfold bank
  simp only [Function.comp_apply]
  cases ModNineDense.Projection.project (compile9 (recover f)) <;> rfl

theorem learn_poly : ComputableInPolyTime learn C (encOption R) :=
  optionMapWithInput (f := fun (_ : CNF Nat) b => Differences.units b)
    bank_poly (Differences.units_poly.comp (snd C Bank))

private theorem clash_poly : ComputableInPolyTime Differences.clash R B := by
  let pin := snd R L
  let negative := pin.fst'.prod (bool_not.comp pin.snd')
  exact anyWithInput (test := fun (p : Clause Nat) (l : Literal Nat) => p.contains l.negate)
    (id' (encIn := R)) (contains (fst R L) negative)

private theorem pinRows_poly : ComputableInPolyTime ProjectedPins.units R C :=
  map (cons' (id' (encIn := L)) (const (encOut := R) []))

theorem finish_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => finish k cap p.1 p.2) (encPair C R) O := by
  let f := fst C R
  let pins := snd C R
  let direct := (Nine.decideCNF_poly k cap).comp f
  let augmented := listAppend' f (pinRows_poly.comp pins)
  let first := (Nine.decideCNF_poly k cap).comp augmented
  let fallback := optionElimWithInput (body := fun (_ : CNF Nat × Clause Nat) (b : Bool) => some b)
    first direct ((optionSome B).comp (snd (encPair C R) B))
  let dead := clash_poly.comp pins
  let empty := (listIsEmpty (encA := L)).comp pins
  refine (dead.ite' (const (some false)) (empty.ite' direct fallback)).of_enc_eq ?_
  rintro ⟨f,pins⟩
  unfold finish
  simp only [Function.comp_apply]
  cases Differences.clash pins <;> cases pins.isEmpty <;> cases Nine.decideCNF k cap (f ++ ProjectedPins.units pins) <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C O :=
  optionElimWithInput (body := finish k cap) learn_poly (const (some false)) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection
