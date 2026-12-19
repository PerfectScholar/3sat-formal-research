import ResidualCyclicWindowRelativeBinarySeparatorRankPairContraction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names bits)
open BinaryTorsoPath.TwoCut (Bits Pins Profile valueAt)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open AffineFrameConsequences (hull hull_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair (orderedPairs ordered_pairs_poly)
local notation "emitDeny_poly" => Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.emit_poly
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold_poly local_state_poly localState)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev Bs := encPair B B
private abbrev O := encOption B
private abbrev Os := encPair O O
private abbrev P := encPair Os Os
private abbrev E := encPair N N
private abbrev Q := encPair S E
private abbrev D := encPair Ns P
private abbrev Ds := encList D
private abbrev C := encPair Q Ds

private theorem pinned_poly (b : Bits) : ComputableInPolyTime (pinned · b) Q S := by
  let p := snd S E
  let s := fst S E
  let row1 := cons' (p.fst'.prod (const b.1 (encOut := B))) (const ([] : Clause Nat))
  let row2 := cons' (p.snd'.prod (const b.2 (encOut := B))) (const ([] : Clause Nat))
  exact s.fst'.prod (cons' row1 (cons' row2 s.snd'))

attribute [local irreducible] pinned AffineRelativeBasis.solveRank in
private theorem profile_poly (cap : Nat) : ComputableInPolyTime (profile cap) Q P := by
  let cell (b : Bits) := (AffineRelativeBasis.solveRank_poly cap).comp (pinned_poly b)
  exact ((cell (false,false)).prod (cell (false,true))).prod ((cell (true,false)).prod (cell (true,true)))

private theorem lookup_poly : ComputableInPolyTime (fun p : Profile × Bits => valueAt p.2 p.1) (encPair P Bs) O := by
  let p := fst P Bs
  let b := snd P Bs
  let row := b.fst'.ite p.snd' p.fst'
  exact b.snd'.ite row.snd' row.fst'

private theorem packList_poly :
    ComputableInPolyTime (fun p : Group => (pack p.1 p.2).toList) D Ds := by
  let lookup := lookup_poly.comp ((fst D Bs).snd'.prod (snd D Bs))
  let ready := allWithInput (test := fun (p : Group) b => (valueAt b p.2).isSome)
    (const (encOut := encList Bs) bits) (optionIsSome lookup)
  have result := ready.ite (cons' (id' (encIn := D)) (const (encOut := Ds) [])) (const (encOut := Ds) [])
  apply result.of_enc_eq
  rintro ⟨ns,p⟩
  change Ds ((pack ns p).toList) =
    Ds (if bits.all (fun b => (valueAt b p).isSome) then [(ns,p)] else [])
  unfold pack
  split <;> simp_all

attribute [local irreducible] profile pack in
theorem selected_poly (cap : Nat) : ComputableInPolyTime (selected cap) Q Ds := by
  let q := fst Q Ns
  let ns := snd Q Ns
  let zones := BinaryTorsoPath.TwoCut.regions_poly.comp ((scaffold_poly.comp (fst S E)).prod (snd S E))
  let localData := local_state_poly.comp (q.fst'.prod ns)
  let report := (profile_poly cap).comp (localData.prod q.snd')
  have checked := flatMapWithInput (f := fun (q : PairQuery) ns =>
    (pack ns (profile cap (localState q.1 ns,q.2))).toList) zones (packList_poly.comp (ns.prod report))
  exact checked.of_enc_eq (fun q => by rw [selected,List.filterMap_eq_flatMap_toList]; rfl)

private theorem combined_poly : ComputableInPolyTime combined Ds P := by
  let check (b : Bits) :=
    let lookup := lookup_poly.comp ((snd Ds D).snd'.prod (const (encOut := Bs) b))
    let yes := beq lookup (const (encOut := O) (some true))
    (optionSome B).comp (allWithInput (test := fun (_ : List Group) (g : Group) => valueAt b g.2 == some true)
      (id' (encIn := Ds)) yes)
  exact ((check (false,false)).prod (check (false,true))).prod ((check (true,false)).prod (check (true,true)))

private theorem erased_poly : ComputableInPolyTime erased Ds Ns := (flatten N).comp (map (fst Ns P))

attribute [local irreducible] combined restAffine erased in
theorem replace_poly : ComputableInPolyTime replace C S := by
  let q := fst Q Ds
  let groups := snd Q Ds
  let remove := erased_poly.comp groups
  let affine := restAffine_poly.comp (q.fst'.prod remove)
  let exterior := TwoTerminal.outsideRows_poly.comp (q.fst'.snd'.prod remove)
  let rows := (emitDeny_poly).comp (q.snd'.prod (combined_poly.comp groups))
  exact affine.prod (listAppend' rows exterior)

attribute [local irreducible] replace selected Saturation.decideReduced in
theorem tryPins_poly (cap : Nat) : ComputableInPolyTime (tryPins cap) Q O := by
  let gs := selected_poly cap
  let emptied := (listIsEmpty' D).comp gs
  let out := (Saturation.decideReduced_poly cap).comp (replace_poly.comp (id'.prod gs))
  exact emptied.ite (const none) out

attribute [local irreducible] tryPins candidates in
theorem tryPairs_poly (cap : Nat) : ComputableInPolyTime (tryPairs cap) S O := by
  let pairs := ordered_pairs_poly.comp candidates_poly
  let f := tryPins_poly cap
  let find := findWithInput (test := fun (s : State) p => (tryPins cap (s,p)).isSome)
    pairs (optionIsSome f)
  have search := optionElimWithInput (body := fun (s : State) p => tryPins cap (s,p))
    find (const none) f
  apply search.of_enc_eq
  intro s
  change O ((orderedPairs (candidates s)).findSome? (fun p => tryPins cap (s,p))) =
    O (((orderedPairs (candidates s)).find? (fun p => (tryPins cap (s,p)).isSome)).elim none
      (fun p => tryPins cap (s,p)))
  rw [← CanonicalResidual.BinaryTorsoPath.TwoCut.Early.find_bind]
  cases ((orderedPairs (candidates s)).find? (fun p => (tryPins cap (s,p)).isSome)) <;> rfl

attribute [local irreducible] Saturation.run ComponentRank.solveParts tryPairs hull in
theorem decideResidual_poly (cap : Nat) : ComputableInPolyTime (decideResidual cap) S O := by
  let decide := (ComponentRank.solveParts_poly cap).comp
    ((id' (encIn := S)).prod (hull_poly.comp (snd G F)))
  exact (orElse_poly decide (tryPairs_poly cap)).comp (Saturation.run_poly cap)

def readClosed (cap : Nat) (s : State) : Option Bool :=
  let facts := hull s.2
  (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap (ComponentRank.enriched s facts))

private theorem readClosed_exact {cap : Nat} {s : State} {b : Bool}
    (small : Small s.2) (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars)
    (out : readClosed cap s = some b) : b = true ↔ Satisfiable s := by
  let facts := hull s.2
  let t := ComponentRank.enriched s facts
  change (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap t) = some b at out
  have enrich : Satisfiable t ↔ Satisfiable s :=
    ComponentRank.enriched_sat (fun _ => AffineFrameConsequences.hull_holds small)
  exact orElse_sound (fun _ => SeparatorRank.decideGiven_exact small scope)
    (fun _ h => (decideResidual_exact (s := t) small h).trans enrich) out

attribute [local irreducible] SeparatorRank.decideGiven decideResidual hull in
private theorem readClosed_poly (cap : Nat) : ComputableInPolyTime (readClosed cap) S O := by
  let state := fst S G
  let facts := snd S G
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S G) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S G) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact (orElse_poly (SeparatorRank.decideGiven_poly cap) ((decideResidual_poly cap).comp enriched)).comp
    (id'.prod (hull_poly.comp (snd G F)))

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then readClosed cap (FrameClosure.closedState s) else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i on
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp on r hr)
    exact (readClosed_exact (FrameClosure.closedState_width width)
      (FrameClosure.closedState_scope s) out).trans (FrameClosure.closedState_sat width)
  · contradiction

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : Saturation.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold Saturation.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let closed := FrameClosure.closedState s
    let facts := hull closed.2
    let t := ComponentRank.enriched closed facts
    let oldResult := SeparatorRank.decideGiven cap closed facts
    change oldResult.orElse (fun _ => Saturation.decideReduced cap t) = some b at old
    change oldResult.orElse (fun _ => decideResidual cap t) = some b
    cases h : oldResult with
    | none =>
      rw [h] at old
      exact decideResidual_retains old
    | some result =>
      rw [h] at old
      exact old
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms selected_poly
#print axioms tryPairs_poly
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction
