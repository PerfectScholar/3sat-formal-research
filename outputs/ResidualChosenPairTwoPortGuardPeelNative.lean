import ResidualChosenPairTwoPortGuardPeelCut
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMergeNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Bits Pins Query assignment)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev M := encPair B B
private abbrev O := encOption B
private abbrev P := encOption O
private abbrev J := encOption F
private abbrev PairCode := encPair L L
private abbrev EntryCode := encPair R (encOption PairCode)
private abbrev Entries := encList EntryCode
private abbrev PhaseCode := encPair N B
private abbrev D := encList (encPair N PhaseCode)

private theorem port_row_poly : ComputableInPolyTime portRow N R := by
  let l₁ := (id' (encIn := N)).prod (const (encOut := B) true)
  let l₂ := (id' (encIn := N)).prod (const (encOut := B) false)
  exact cons' l₁ (cons' l₂ (const (encOut := R) []))

attribute [local irreducible] portRow in
private theorem padded_poly : ComputableInPolyTime padded Q F :=
  cons' (port_row_poly.comp (snd F E).fst') (cons' (port_row_poly.comp (snd F E).snd') (fst F E))

attribute [local irreducible] read in
private theorem profile_at_poly :
    ComputableInPolyTime (fun p : Table × Pins => profileAt p.1 p.2) (encPair D E) P := by
  let state := fst D E
  let pins := snd D E
  let u := PhaseMerge.read_poly.comp (state.prod pins.fst')
  let v := PhaseMerge.read_poly.comp (state.prod pins.snd')
  let code := (optionSome O).comp ((optionSome B).comp (bool_xor.comp (u.snd'.prod v.snd')))
  exact ite_decide (decide_eq' u.fst' v.fst') code (const (encOut := P) (some none))

attribute [local irreducible] profileAt padded imprint table flags in
theorem summarize_poly : ComputableInPolyTime summarize Q P := by
  let data := encPair Entries D
  let initial := (snd F E).prod (imprint_poly.comp padded_poly)
  let pack := (fst E Entries).prod ((snd E Entries).prod (PhaseMerge.table_poly.comp (snd E Entries)))
  let dir := snd E data
  let live := (listIsEmpty' R).comp (PhaseMerge.flags_poly.comp dir)
  let status := profile_at_poly.comp (dir.snd'.prod (fst E data))
  exact (live.ite status (const (encOut := P) none)).comp (pack.comp initial)

private theorem guard_cell_poly (b : Bits) :
    ComputableInPolyTime (fun p : Pins × Rows => p.2.eval (assignment p.1 b))
      (encPair E F) B := by
  let p := fst (encPair E F) N
  let v := snd (encPair E F) N
  let a := (beq v p.fst'.fst').ite (const (encOut := B) b.1) (const (encOut := B) b.2)
  exact CNF.computableInPolyTime_eval
    (σ := fun (p : Pins × Rows) v => assignment p.1 b v) (snd E F) a

attribute [local irreducible] BinaryTorsoPath.TwoCut.guard in
theorem guard_parities_poly : ComputableInPolyTime guardParities Q M := by
  let equal := bool_or' (guard_cell_poly (false,false)) (guard_cell_poly (true,true))
  let unequal := bool_or' (guard_cell_poly (false,true)) (guard_cell_poly (true,false))
  exact (equal.prod unequal).comp ((snd F E).prod BinaryTorsoPath.TwoCut.guard_poly)

private theorem guard_match_poly :
    ComputableInPolyTime (fun p : Parities × Profile => acceptsAt p.1 p.2) (encPair M P) B := by
  let raw := encPair M O
  let par := (fst raw B).fst'
  let bit := snd raw B
  let check := bit.ite (bool_not.comp par.fst') (bool_not.comp par.snd')
  let inside := optionElimWithInput (body := fun (p : Parities × Option Bool) bit =>
    if bit then !p.1.1 else !p.1.2) (snd M O) (const (encOut := B) true) check
  exact optionElimWithInput (body := fun (p : Parities × Profile) r =>
    r.elim true fun bit => if bit then !p.1.1 else !p.1.2)
    (snd M P) (const (encOut := B) false) (inside.comp ((fst (encPair M P) O).fst'.prod (snd (encPair M P) O)))

attribute [local irreducible] summarize acceptsAt guardParities BinaryTorsoPath.TwoCut.regions TwoTerminal.localRows in
theorem selected_poly : ComputableInPolyTime selected Q (encList K) := by
  let data := encPair Q M
  let q := (fst data K).fst'
  let inside := snd data K
  let arm := TwoTerminal.localRows_poly.comp (q.fst'.prod inside)
  let verdict := summarize_poly.comp (arm.prod q.snd')
  let decision := guard_match_poly.comp ((fst data K).snd'.prod verdict)
  let all := filterWithInput
    (test := fun (p : Query × Parities) s => acceptsAt p.2 (summarize (TwoTerminal.localRows p.1.1 s,p.1.2)))
    (BinaryTorsoPath.TwoCut.regions_poly.comp (fst Q M)) decision
  exact all.comp (id'.prod guard_parities_poly)

attribute [local irreducible] selected in
theorem cut_poly : ComputableInPolyTime cut Q F :=
  TwoTerminal.outsideRows_poly.comp ((fst F E).prod ((flatten N).comp selected_poly))

attribute [local irreducible] cut in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Rows × Pins => offer p.1 p.2) Q J := by
  let raw := fst F F
  let rest := snd F F
  let len := length_list R
  let smaller := unary_lt' (len.comp rest) (len.comp raw)
  let progress := ite_decide smaller ((optionSome F).comp rest) (const (encOut := J) none)
  let seeds := snd F E
  exact ite_decide (decide_eq' seeds.fst' seeds.snd') (const (encOut := J) none)
    (progress.comp ((fst F E).prod cut_poly))

attribute [local irreducible] offer in
theorem best_poly : ComputableInPolyTime best F J :=
  findSome_poly (offer := offer) BinaryTorsoPath.TwoCut.candidates_poly offer_poly

attribute [local irreducible] best PhaseMerge.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F O := by
  let run := PhaseMerge.solve_poly.comp (snd F F)
  let fallback := PhaseMerge.solve_poly.comp (fst F F)
  let returnBit := (optionSome B).comp (snd (encPair F F) B)
  have improved : ComputableInPolyTime
      (fun p : Rows × Rows => (PhaseMerge.solve p.2).orElse (fun _ => PhaseMerge.solve p.1))
      (encPair F F) O := (optionElimWithInput
        (body := fun (_ : Rows × Rows) b => some b) run fallback returnBit).of_enc_eq (fun p => by
    simp only [Function.comp_apply]
    cases PhaseMerge.solve p.2 <;> rfl)
  let choose := optionElimWithInput
    (body := fun (f g : Rows) => (PhaseMerge.solve g).orElse (fun _ => PhaseMerge.solve f))
    best_poly PhaseMerge.solve_poly improved
  exact narrow_poly.ite choose PhaseMerge.solve_poly

#print axioms summarize_poly
#print axioms guard_parities_poly
#print axioms selected_poly
#print axioms cut_poly
#print axioms best_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort
