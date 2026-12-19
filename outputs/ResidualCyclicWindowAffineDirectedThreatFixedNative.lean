import ResidualCyclicWindowAffineDirectedThreatFixed

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open SharedAffineDenialReplay (encBook)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev S := encPair G F
private abbrev P := encPair S F
private abbrev W := encPair B F
private abbrev Cache := encPair encBook (encPair F F)
private abbrev Inputs := encPair S L
private abbrev Out := encOption B

attribute [local irreducible] SourceEnvelope.envelope ThreatClosure.threats in
theorem plan_poly : ComputableInPolyTime (fun q : State × Literal Nat => plan q.1 q.2) Inputs P :=
  ((fst S L).fst'.prod SourceEnvelope.envelope_poly).prod ThreatClosure.threats_poly

private theorem frame_for_poly : ComputableInPolyTime (fun q : Plan × CNF Nat => frameFor q.1 q.2)
    (encPair P F) S := by
  let data := fst P F
  exact data.fst'.fst'.prod (listAppend' data.fst'.snd' (snd P F))

attribute [local irreducible] rejects frameFor in
theorem step_poly : ComputableInPolyTime (fun q : Plan × CNF Nat => step q.1 q.2) (encPair P F) F := by
  let prior := snd P F
  let pre := (Conditional.setup_poly.comp frame_for_poly).prod (prior.prod (fst P F).snd')
  let Q := encPair Cache (encPair F F)
  let input := fst Q R
  let r := snd Q R
  let present := contains input.snd'.fst' r
  let bad := ThreatClosure.rejects_poly.comp (input.fst'.prod r)
  let kept := filterWithInput (test := fun (q : Conditional.Env × (CNF Nat × CNF Nat)) c =>
    q.2.1.contains c || rejects q.1 c)
    (snd Cache (encPair F F)).snd' (bool_or' present bad)
  exact kept.comp pre

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime (fun q : Plan × Snapshot => tick q.1 q.2) (encPair P W) W := by
  let before := snd P W
  let next := step_poly.comp ((fst P W).prod before.snd')
  let oldSize := (length_list R).comp (snd F F)
  let newSize := (length_list R).comp (fst F F)
  let mark := (beq newSize oldSize).prod (fst F F)
  exact before.fst'.ite before (mark.comp (next.prod before.snd'))

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close P F := by
  let fuel := (length_list R).comp (snd S F)
  have limit : ComputableInPolyTime (fun p : Plan => (false,p.2)) P W :=
    (const false).prod (snd S F)
  have bound (p : Plan) (i : Nat) (_ : i ≤ p.2.length) :
      (W ((tick p)^[i] (false,[]))).length ≤ (W (false,p.2)).length := by
    have keep : (replay p i).2.Sublist p.2 :=
      (replay_exact p i).1.symm ▸ rounds_sublist p i
    rw [length_encPair,length_encPair]
    cases (replay p i).1 <;> exact Nat.add_le_add_left (length_encList_sublist R keep) _
  exact (snd B F).comp
    (iterateWith (par := id) (step := tick) id' fuel (const (false,[])) tick_poly limit.polyBounded_length bound)

attribute [local irreducible] plan close frameFor in
theorem frame_poly : ComputableInPolyTime (fun q : State × Literal Nat => frame q.1 q.2) Inputs F :=
  ((frame_for_poly.comp (id'.prod close_poly)).snd').comp plan_poly

attribute [local irreducible] frame compileAgainst in
theorem compile_poly : ComputableInPolyTime (fun q : State × Literal Nat => compile q.1 q.2) Inputs S :=
  ThreatClosure.compile_against_poly.comp (id'.prod frame_poly)

attribute [local irreducible] compile ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun q : State × Literal Nat => mask q.1 q.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_poly) (const none)

#print axioms step_poly
#print axioms close_poly
#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed
