import ResidualCyclicWindowAffineDirectedCollectiveCompile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open SharedAffineDenialReplay (encBook encCut)

set_option maxRecDepth 17800
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev U := encPair (encPair O encBook) R
private abbrev E := encPair L R
private abbrev T := encList E
private abbrev C := encPair U T
private abbrev J := encPair C R
private abbrev Out := encOption B
private abbrev Inputs := encPair S L

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

attribute [local irreducible] GuardImplicationTable.precedes in
private theorem group_poly : ComputableInPolyTime
    (fun p : (Oracle × Clause Nat) × Literal Nat => group p.1.1 p.1.2 p.2)
    (encPair (encPair O R) L) R := by
  let D := encPair (encPair O R) L
  let p := fst D L
  let u := snd D L
  let test := GuardImplicationTable.precedes_poly.comp
    (p.fst'.fst'.prod (p.snd'.prod (negate_poly.comp u)))
  exact filterWithInput (test := fun (p : (Oracle × Clause Nat) × Literal Nat) (u : Literal Nat) =>
    GuardImplicationTable.precedes p.1.1 p.2 (Std.Sat.Literal.negate u)) (fst (encPair O R) L).snd' test

attribute [local irreducible] UnitExchange.prepare group in
theorem prepare_poly : ComputableInPolyTime prepare S C := by
  let u := fst U L
  let l := snd U L
  let table := mapWithInput (f := fun (c : UnitExchange.Cache) v => (v,group c.1.1 c.2 v))
    (snd (encPair O encBook) R) (l.prod (group_poly.comp ((u.fst'.fst'.prod u.snd').prod l)))
  exact (id'.prod table).comp UnitExchange.prepare_poly

attribute [local irreducible] SharedAffineDenialReplay.condition SharedAffineDenialReplay.survives in
theorem learn_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => learn p.1 p.2) J R := by
  let c := fst C R
  let book := c.fst'.fst'.snd'
  let known := snd C R
  let cut := SharedAffineDenialReplay.condition_poly.comp (book.prod known)
  let K := encPair (encPair encBook encCut) (encPair R T)
  let input := fst K E
  let entry := snd K E
  let old := contains input.snd'.fst' entry.fst'
  let live := SharedAffineDenialReplay.survives_poly.comp
    (input.fst'.fst'.prod (input.fst'.snd'.prod entry.snd'))
  let filtered := filterWithInput
    (test := fun (p : (SharedAffineDenialReplay.Book × SharedAffineDenialReplay.Cut) × (Clause Nat × List Entry)) (v : Entry) =>
      !(p.2.1.contains v.1) && !(SharedAffineDenialReplay.survives p.1.1 p.1.2 v.2))
    (snd (encPair encBook encCut) (encPair R T)).snd'
    (bool_and' (bool_not.comp old) (bool_not.comp live))
  exact ((map (fst L R)).comp filtered).comp ((book.prod cut).prod (known.prod c.snd'))

attribute [local irreducible] learn UnitExchange.consistent UnitExchange.search UnitExchange.close in
theorem search_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => search p.1 p.2) J B := by
  let c := fst C R
  let r := snd C R
  let known := listAppend' r (UnitExchange.close_poly.comp (c.fst'.prod r))
  let prior := UnitExchange.consistent_poly.comp (c.fst'.prod known)
  let learned := learn_poly.comp (c.prod known)
  let both := listAppend' known learned
  exact bool_or' (bool_not.comp prior) (UnitExchange.search_poly.comp (c.fst'.prod both))

attribute [local irreducible] Fixed.frame in
private theorem base_poly : ComputableInPolyTime (fun p : State × Literal Nat => base p.1 p.2) Inputs S :=
  (fst S L).fst'.prod Fixed.frame_poly

attribute [local irreducible] prepare search in
theorem learn_from_poly : ComputableInPolyTime (fun p : State × CNF Nat => learnFrom p.1 p.2) (encPair S F) F := by
  let f := snd (encPair C F) R
  let c := (fst (encPair C F) R).fst'
  let scan := filterWithInput (test := fun (p : Cache × CNF Nat) r => search p.1 r)
    (snd C F) (search_poly.comp (c.prod f))
  exact scan.comp ((prepare_poly.comp (fst S F)).prod (snd S F))

attribute [local irreducible] base learnFrom ThreatClosure.threats in
theorem frame_poly : ComputableInPolyTime (fun p : State × Literal Nat => frame p.1 p.2) Inputs F :=
  (listAppend' (fst S F).snd' learn_from_poly).comp (base_poly.prod ThreatClosure.threats_poly)

attribute [local irreducible] frame compileAgainst in
theorem compile_poly : ComputableInPolyTime (fun p : State × Literal Nat => compile p.1 p.2) Inputs S :=
  ThreatClosure.compile_against_poly.comp (id'.prod frame_poly)

attribute [local irreducible] compile ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun p : State × Literal Nat => mask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_poly) (const none)

#print axioms prepare_poly
#print axioms search_poly
#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective
