import ResidualAdaptivePairRowQuotientEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Pins Query Bits)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000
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
private abbrev Ms := encList M
private abbrev O := encOption B
private abbrev D := encPair E (encPair F F)
private abbrev PairCode := encPair L L

private theorem key_poly : ComputableInPolyTime key L N := by
  let timesTwo := binary_mul' (const (encOut := N) 2) (fst N B)
  let bit := (snd N B).ite (const (encOut := N) 1) (const (encOut := N) 0)
  exact (binary_add' timesTwo bit).of_enc_eq (fun ⟨v,b⟩ => by cases b <;> rfl)

attribute [local irreducible] key in
private theorem sorted_poly : ComputableInPolyTime sorted R R := by
  let x := (fst (encPair R L) L).snd'
  let y := snd (encPair R L) L
  exact insertionSortWithInput (r := fun (_ : Clause') a b => key a ≤ key b) id'
    (binary_le' (key_poly.comp x) (key_poly.comp y))

attribute [local irreducible] key in
private theorem vote_poly : ComputableInPolyTime vote PairCode O := by
  let x := key_poly.comp (fst L L)
  let y := key_poly.comp (snd L L)
  exact ite_decide (decide_eq' x y) (const (encOut := O) none) ((optionSome B).comp (binary_lt' x y))

attribute [local irreducible] vote in
private theorem rank_poly :
    ComputableInPolyTime (fun p : Clause' × Clause' => rank p.1 p.2) (encPair R R) O :=
  findSome_poly (offer := fun (_ : Clause' × Clause') p => vote p) (zip L L)
    (vote_poly.comp (snd (encPair R R) PairCode))

attribute [local irreducible] rank in
private theorem choose_poly :
    ComputableInPolyTime (fun p : Clause' × Clause' => choose p.1 p.2) (encPair R R) R :=
  (optionGetDWithInput rank_poly (const true)).ite (fst R R) (snd R R)

theorem canonical_poly : ComputableInPolyTime canonical R R :=
  choose_poly.comp (sorted_poly.prod (sorted_poly.comp (map Peel.negate_poly)))

theorem quotient_poly : ComputableInPolyTime quotient F F :=
  AutarkyProfile.uniqueRows_poly.comp (map canonical_poly)

private theorem short_test_poly :
    ComputableInPolyTime (fun r : Clause' => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const (encOut := encUnary) 2)

attribute [local irreducible] quotient Peel.code in
theorem clustered_code_poly : ComputableInPolyTime clusteredCode F F := by
  let low := filter short_test_poly
  let high := filter (bool_not.comp short_test_poly)
  exact listAppend' low (Peel.code_poly.comp (quotient_poly.comp high))

attribute [local irreducible] clusteredCode in
private theorem prepared_poly : ComputableInPolyTime prepared Q D := by
  let port := snd F E
  let ns := cons' port.fst' (cons' port.snd' (const (encOut := K) []))
  let query := (fst F E).prod ns
  let payload := (clustered_code_poly.comp (TwoTerminal.outsideRows_poly.comp query)).prod
    (TwoTerminal.localRows_poly.comp query)
  exact port.prod payload

attribute [local irreducible] prepared PinnedBinary.prepared tryPhase in
private theorem supported_poly :
    ComputableInPolyTime (fun p : List Bits × Query => supported p.1 p.2) (encPair Ms Q) B := by
  let action := try_phase_poly.comp ((fst (encPair Ms D) M).snd'.prod (snd (encPair Ms D) M))
  let all := allWithInput (test := fun (p : List Bits × Prepared) b => tryPhase p.2 b) (fst Ms D) action
  let next := all.comp ((fst Ms Q).prod (prepared_poly.comp (snd Ms Q)))
  let prev := all.comp ((fst Ms Q).prod (PinnedBinary.prepared_poly.comp (snd Ms Q)))
  exact bool_or' next prev

attribute [local irreducible] supported admitted BinaryTorsoPath.TwoCut.regions TwoTerminal.localRows in
theorem selected_poly : ComputableInPolyTime selected Q (encList K) := by
  let context := encPair Q Ms
  let query := (fst context K).fst'
  let form := TwoTerminal.localRows_poly.comp (query.fst'.prod (snd context K))
  let step := supported_poly.comp ((fst context K).snd'.prod (form.prod query.snd'))
  let chosen := filterWithInput
    (test := fun (p : Query × List Bits) s => supported p.2 (TwoTerminal.localRows p.1.1 s,p.1.2))
    (BinaryTorsoPath.TwoCut.regions_poly.comp (fst Q Ms)) step
  exact chosen.comp (id'.prod PinnedBinary.admitted_poly)

attribute [local irreducible] selected in
theorem cut_poly : ComputableInPolyTime cut Q F :=
  TwoTerminal.outsideRows_poly.comp ((fst F E).prod ((flatten N).comp selected_poly))

attribute [local irreducible] cut PinnedBinary.solve in
private theorem try_cut_poly :
    ComputableInPolyTime (fun p : Rows × Pins => tryCut p.1 p.2) Q O := by
  let raw := fst F F
  let rest := snd F F
  let len := length_list R
  let smaller := unary_lt' (len.comp rest) (len.comp raw)
  let next := ite_decide smaller (PinnedBinary.solve_poly.comp rest) (const (encOut := O) none)
  let p := snd F E
  exact ite_decide (decide_eq' p.fst' p.snd') (const (encOut := O) none)
    (next.comp ((fst F E).prod cut_poly))

attribute [local irreducible] tryCut in
theorem attempt_poly : ComputableInPolyTime attempt F O :=
  findSome_poly (offer := tryCut) BinaryTorsoPath.TwoCut.candidates_poly try_cut_poly

attribute [local irreducible] attempt narrow PinnedBinary.solve in
theorem solve_poly : ComputableInPolyTime solve F O := by
  let faster := optionElimWithInput (body := fun (_ : Rows) b => some b) attempt_poly
    PinnedBinary.solve_poly ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite faster PinnedBinary.solve_poly).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · simp only [ite_true]
      cases attempt f <;> rfl)

theorem P_eq_NP_if_adaptive_decider (d : Rows → Bool) (time : ComputableInPolyTime d F B)
    (correct : ∀ f, f.IsExactThreeDistinct → quotient f = f → (d f = true ↔ ∃ a, Adaptive a f))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply AdaptiveThree_npComplete.P_eq_NP_of_mem_P (enc := enc)
  let keep := bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (time.comp quotient_poly)
  refine mem_P.mpr ⟨_,keep,fun f => ?_⟩
  change (f.IsExactThreeDistinct ∧ ∃ a, Adaptive a (quotient f)) ↔
    (EUThreeSAT.syntaxCheck f && d (quotient f)) = true
  rw [Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff]
  exact ⟨fun ⟨width,h⟩ => ⟨width,(correct _ (quotient_width width) (quotient_idem f)).mpr h⟩,
    fun ⟨width,h⟩ => ⟨width,(correct _ (quotient_width width) (quotient_idem f)).mp h⟩⟩

#print axioms canonical_poly
#print axioms quotient_poly
#print axioms clustered_code_poly
#print axioms selected_poly
#print axioms attempt_poly
#print axioms solve_poly
#print axioms P_eq_NP_if_adaptive_decider

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
