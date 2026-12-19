import ResidualCommonBoundaryRelativeRouting
import ResidualCommonBoundaryUnitRoutingNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Ns := encList N
private abbrev O := encOracle
private abbrev Ts := encPair O O
private abbrev Y := encPair Ts (encPair L L)
private abbrev S := encPair Ts R
private abbrev SN := encPair Ts Ns
private abbrev U := encPair (encPair C C) Ns
private abbrev A := encPair O C
private abbrev Out := encOption C

private theorem transfer_poly :
    ComputableInPolyTime (fun p : (Oracle × Oracle) × (Lit × Lit) => transfer p.1.1 p.1.2 p.2.1 p.2.2) Y B := by
  let tables := fst Ts (encPair L L)
  let pins := snd Ts (encPair L L)
  let pair := cons' pins.fst' (cons' pins.snd' (const (encOut := R) []))
  let weak := GuardedPrivateEnvelope.pins_poly.comp (tables.snd'.prod pair)
  let strong := ProjectedPins.Shared.compatible_poly.comp (tables.fst'.prod pins)
  exact bool_or' (bool_not.comp weak) strong

private theorem checkPairs_poly :
    ComputableInPolyTime (fun p : (Oracle × Oracle) × List Nat => checkPairs p.1.1 p.1.2 p.2) SN B := by
  let Outer := encPair S L
  let ctx := fst Outer L
  let args := ctx.fst'.fst'.prod (ctx.snd'.prod (snd Outer L))
  let once := allWithInput
    (test := fun (p : ((Oracle × Oracle) × Clause Nat) × Lit) r => transfer p.1.1.1 p.1.1.2 p.2 r)
    (fst S L).snd' (transfer_poly.comp args)
  let twice := allWithInput
    (test := fun (p : (Oracle × Oracle) × Clause Nat) l => p.2.all (transfer p.1.1 p.1.2 l))
    (snd Ts R) once
  exact twice.comp ((fst Ts Ns).prod (UnitProjection.literals_poly.comp (snd Ts Ns)))

theorem scan_poly : ComputableInPolyTime (fun p : (Oracle × Oracle) × List Nat => scan p.1.1 p.1.2 p.2) SN B := by
  let guards := fst Ts Ns
  let bad := guards.snd'.fst'
  let live := bool_not.comp guards.fst'.fst'
  exact bool_or' bad (bool_and' live checkPairs_poly)

private theorem allowed_poly : ComputableInPolyTime allowed U A := by
  let c := fst (encPair C C) Ns
  let f := listAppend' c.fst' c.snd'
  let pair := (build_poly.comp f).prod (snd (encPair C C) Ns)
  exact ((fst O Ns).prod UnitProjection.units_poly).comp pair

attribute [local irreducible] GuardImplicationTable.build scan allowed in
theorem run_poly : ComputableInPolyTime run U Out := by
  let Q := encPair U A
  let old := fst U A
  let pack := snd U A
  let weak := build_poly.comp (listAppend' old.fst'.fst' pack.snd')
  let use := scan_poly.comp ((pack.fst'.prod weak).prod old.snd')
  let output := use.ite ((optionSome C).comp pack.snd') (const none)
  exact (output.comp ((id' (encIn := U)).prod allowed_poly)).of_enc_eq (fun q => by unfold run; rfl)

#print axioms scan_poly
#print axioms run_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeUnits

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev K := encPair L L
private abbrev P := encPair C K
private abbrev U := encOption C
private abbrev O := encOption B

private theorem binaryRest_poly : ComputableInPolyTime binaryRest P C :=
  (filter (unary_le' (length_list L) (const 2))).comp UnitRouting.rest_poly

private theorem background_poly : ComputableInPolyTime background P C := by
  let turn := (fst N B).prod (bool_not.comp (snd N B))
  let unit := cons' turn (const (encOut := R) [])
  let group := snd C K
  exact cons' (unit.comp group.fst') (cons' (unit.comp group.snd') binaryRest_poly)

private theorem query_poly : ComputableInPolyTime query P (encPair (encPair C C) (encList N)) :=
  (background_poly.prod UnitRouting.tails_poly).prod UnitRouting.surface_poly

attribute [local irreducible] UnitRouting.admitted RelativeUnits.run UnitRouting.fit query in
theorem plan_poly : ComputableInPolyTime plan P U := by
  let first := RelativeUnits.run_poly.comp query_poly
  let send := optionElimWithInput (body := fun (p : UnitRouting.Job) u => UnitRouting.fit p u)
    first (const none) UnitRouting.fit_poly
  exact (UnitRouting.admitted_poly.ite send (const none)).of_enc_eq (fun p => by
    cases go : UnitRouting.admitted p <;> cases h : RelativeUnits.run (query p) <;> simp [plan,go,h])

private theorem repeatedPlan_poly (visitRepeated : Bool) : ComputableInPolyTime (repeatedPlan visitRepeated) P U :=
  (beq (unary_le' (const 2) ((length_list R).comp CommonBoundary.group_poly)) (const visitRepeated)).ite
    plan_poly (const none)

private theorem pass_poly (repeats : Bool) :
    ComputableInPolyTime (fun f : CNF Nat => (keys f).findSome? (fun k => repeatedPlan repeats (f,k))) C U :=
  Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun f k => repeatedPlan repeats (f,k)) CommonBoundary.keys_poly (repeatedPlan_poly repeats)

attribute [local irreducible] sharedScan in
theorem scan_poly : ComputableInPolyTime scan C U := by
  have first : ComputableInPolyTime sharedScan C U := by
    unfold sharedScan
    exact pass_poly true
  let machine := optionElimWithInput (body := fun (_ : CNF Nat) g => some g)
    first (pass_poly false) ((optionSome C).comp (snd C C))
  exact machine.of_enc_eq (fun f => by cases h : sharedScan f <;> simp [scan,h])

theorem offer_poly : ComputableInPolyTime offer C U :=
  scan_poly.comp CommonBoundary.snapshot_poly.snd'

def attempt (f : CNF Nat) : Option Bool := (offer f).bind ShortResolution.attemptCNF

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,selected,out⟩ := Option.bind_eq_some_iff.mp hit
  exact (ShortResolution.attemptCNF_sound out).trans (offer_sat selected)

attribute [local irreducible] offer ShortResolution.attemptCNF in
private theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have decideAgain : ComputableInPolyTime ShortResolution.attemptCNF C O := ShortResolution.attemptCNF_poly
  let run := optionElimWithInput (body := fun (_ : CNF Nat) g => ShortResolution.attemptCNF g)
    offer_poly (const none) (decideAgain.comp (snd C C))
  exact run.of_enc_eq (fun f => by cases h : offer f <;> simp [attempt,h])

def solve (f : CNF Nat) : Option Bool := (UnitRouting.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (already : UnitRouting.solve f = some b) :
    solve f = some b := by simp [solve,already]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases earlier : UnitRouting.solve f with
  | none => exact attempt_exact (by simpa [solve,earlier] using hit)
  | some c => exact UnitRouting.solve_exact (by simpa [solve,earlier] using hit)

attribute [local irreducible] UnitRouting.solve attempt in
theorem solve_poly : ComputableInPolyTime solve C O := by
  let machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    UnitRouting.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact machine.of_enc_eq (fun f => by cases h : UnitRouting.solve f <;> simp [solve,h])

#print axioms plan_poly
#print axioms offer_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting
