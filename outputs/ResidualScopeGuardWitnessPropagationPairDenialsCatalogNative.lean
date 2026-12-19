import ResidualScopeGuardWitnessPropagationPairDenials
import ResidualScopeGuardWitnessPropagationSignalsCatalogNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signals (pin_poly trace_poly encTrace)

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encBoard
private abbrev TN := encPair T N
private abbrev NN := encPair N N
private abbrev TNN := encPair T NN

abbrev encCell := encPair R encTrace
abbrev encTrial := encList encCell
abbrev encCatalog := encList encTrial

private theorem baseTrial_poly : ComputableInPolyTime baseTrial T encTrial :=
  cons' ((const (encOut := R) []).prod trace_poly) (const [])

private theorem oneCell_poly (s : Bool) : ComputableInPolyTime
    (fun p : Board × Nat => cell p.1 [(p.2,s)]) TN encCell := by
  let l := (snd T N).prod (const (encOut := B) s)
  have prepare := pin_poly.comp ((fst T N).prod l)
  exact (cons' l (const (encOut := R) [])).prod (trace_poly.comp prepare)

private theorem singleTrial_poly : ComputableInPolyTime (fun p : Board × Nat => singleTrial p.1 p.2) TN encTrial :=
  cons' (oneCell_poly false) (cons' (oneCell_poly true) (const []))

private theorem twoCell_poly (s t : Bool) : ComputableInPolyTime
    (fun p : Board × (Nat × Nat) => cell p.1 [(p.2.1,s),(p.2.2,t)]) TNN encCell := by
  let ns := snd T NN
  let l := ns.fst'.prod (const (encOut := B) s)
  let r := ns.snd'.prod (const (encOut := B) t)
  have step := pin_poly.comp ((fst T NN).prod l)
  have done := pin_poly.comp (step.prod r)
  exact (cons' l (cons' r (const (encOut := R) []))).prod (trace_poly.comp done)

private theorem pairTrial_poly : ComputableInPolyTime (fun p : Board × (Nat × Nat) => pairTrial p.1 p.2.1 p.2.2)
    TNN encTrial := by
  exact cons' (twoCell_poly false false) (cons' (twoCell_poly false true)
    (cons' (twoCell_poly true false) (cons' (twoCell_poly true true) (const []))))

private abbrev D := encPair T Ns

private theorem allSingles_poly : ComputableInPolyTime (fun p : Board × List Nat => p.2.map (singleTrial p.1))
    D encCatalog := by
  have packed : ComputableInPolyTime (fun p : (Board × List Nat) × Nat => (p.1.1,p.2)) (encPair D N) TN :=
    (fst D N).fst'.prod (snd D N)
  have code := singleTrial_poly.comp packed
  have run : ComputableInPolyTime (fun p : (Board × List Nat) × Nat => singleTrial p.1.1 p.2) (encPair D N) encTrial :=
    code.of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : Board × List Nat) x => singleTrial p.1 x) (snd T Ns) run

private abbrev DX := encPair D N

private theorem eligible_poly : ComputableInPolyTime (fun p : (Board × List Nat) × Nat => p.1.2.filter fun y => decide (p.2 < y))
    DX Ns := by
  let p := fst DX N
  let y := snd DX N
  exact filterWithInput (test := fun (p : (Board × List Nat) × Nat) y => decide (p.2 < y)) (fst D N).snd'
    (binary_lt' p.snd' y)

private theorem slice_poly : ComputableInPolyTime (fun p : (Board × List Nat) × Nat =>
    (p.1.2.filter fun y => decide (p.2 < y)).map (pairTrial p.1.1 p.2)) DX encCatalog := by
  let p := fst DX N
  let y := snd DX N
  have packed : ComputableInPolyTime (fun p : ((Board × List Nat) × Nat) × Nat => (p.1.1.1,p.1.2,p.2))
      (encPair DX N) TNN := p.fst'.fst'.prod (p.snd'.prod y)
  have code := pairTrial_poly.comp packed
  have run : ComputableInPolyTime (fun p : ((Board × List Nat) × Nat) × Nat => pairTrial p.1.1.1 p.1.2 p.2)
      (encPair DX N) encTrial := code.of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : (Board × List Nat) × Nat) y => pairTrial p.1.1 p.2 y) eligible_poly run

private theorem allPairs_poly : ComputableInPolyTime (fun p : Board × List Nat =>
    p.2.flatMap fun x => (p.2.filter fun y => decide (x < y)).map (pairTrial p.1 x)) D encCatalog :=
  flatMapWithInput (f := fun (p : Board × List Nat) x => (p.2.filter fun y => decide (x < y)).map (pairTrial p.1 x))
    (snd T Ns) slice_poly

theorem listTrials_poly : ComputableInPolyTime listTrials D encCatalog :=
  cons' (baseTrial_poly.comp (fst T Ns)) (listAppend' allSingles_poly allPairs_poly)

theorem catalog_poly : ComputableInPolyTime catalog T encCatalog := by
  have outside : ComputableInPolyTime Envelope.exterior T C := map (fst R R)
  have ns := (CNF.computableInPolyTime_distinctVars N).comp outside
  exact listTrials_poly.comp (id'.prod ns)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials
