import ResidualAffineHallPairFeedback

namespace CanonicalResidual.AffineHallDemands.PairFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin PinSummary.ExteriorScope SemanticSupport ProjectionWidth BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev Ds := encList (encPair R encUnary)
private abbrev Rs := encList Vs
private abbrev P := encPair (encPair C C) Ts
private abbrev S := encPair P C
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev K := encPair G (encPair C C)
private abbrev O := encOption encBool

set_option maxHeartbeats 950000

theorem tagged_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => tagged p.1 p.2) (encPair C C) Ts := by
  let front := encPair C Ts
  let ready := encPair front Vs
  have raw := ChoiceMatching.tags_poly.comp ((fst C C).prod
    (ChoicePair.options_poly.comp ((zipIdx R).comp (snd C C))))
  have prepared := ((id' (encIn := front)).prod keep_labels_poly).comp ((fst C C).prod raw)
  let x := fst ready T
  have result := mapWithInput (f := fun (p : (CNF Nat × List ChoiceMatching.Tag) × List ChoicePair.Choice) t => relabel p.2 t)
    (fst front Vs).snd' (relabel_poly.comp (x.snd'.prod (snd ready T)))
  exact (result.comp prepared).of_enc_eq (fun _ => rfl)

theorem pins_poly : ComputableInPolyTime pins R R := by
  have opposite : ComputableInPolyTime Unate.flip L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact map opposite

private theorem choose_live_poly : ComputableInPolyTime
    (fun x : (CNF Nat × Clause Nat) × ChoiceMatching.Tag => chooseLive x.1.1 x.1.2 x.2)
    (encPair (encPair C R) T) encBool := by
  let x := fst (encPair C R) T
  let t := snd (encPair C R) T
  exact bool_not.comp (BinaryAffine.blocked_poly.comp (x.fst'.prod (cons' t.fst'.snd' x.snd')))

private theorem allowed_pins_poly : ComputableInPolyTime (fun p : Plan × Clause Nat =>
    ChoiceMatching.lists (p.1.2.filter (chooseLive p.1.1.1 p.2)) p.1.1.2.zipIdx) (encPair P R) Rs := by
  let data := fst P R
  let x := fst (encPair P R) T
  let t := snd (encPair P R) T
  have live := choose_live_poly.comp ((x.fst'.fst'.fst'.prod x.snd').prod t)
  have tags := filterWithInput (test := fun (p : Plan × Clause Nat) t => chooseLive p.1.1.1 p.2 t) data.snd' live
  exact ChoiceMatching.lists_poly.comp (tags.prod ((zipIdx R).comp data.fst'.snd'))

theorem rejects_poly : ComputableInPolyTime (fun p : Plan × Clause Nat => rejects p.1 p.2) (encPair P R) encBool := by
  let data := fst P R
  have blocked := BinaryAffine.blocked_poly.comp (data.fst'.fst'.prod (snd P R))
  have noMatch := bool_not.comp (ChoiceMatching.decideMatch_poly.comp allowed_pins_poly)
  have program := (blocked.ite (const (encOut := encBool) true) noMatch).comp (data.prod (pins_poly.comp (snd P R)))
  refine program.of_enc_eq ?_
  intro p
  change encBool (BinaryAffine.blocked p.1.1.1 (pins p.2) || !ChoiceMatching.decideMatch (allowed p.1 p.2)) =
    encBool (if BinaryAffine.blocked p.1.1.1 (pins p.2) = true then true else !ChoiceMatching.decideMatch (allowed p.1 p.2))
  cases BinaryAffine.blocked p.1.1.1 (pins p.2) <;> rfl

private theorem useful_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => useful p.1 p.2) (encPair C R) encBool := by
  let table := fst C R
  let row := snd C R
  have nonempty := bool_not.comp ((listIsEmpty' L).comp row)
  have negative := allWithInput (test := fun (_ : CNF Nat × Clause Nat) (l : Literal Nat) => !l.2) row
    (bool_not.comp (snd (encPair C R) L).snd')
  have new := bool_not.comp (BinaryAffine.blocked_poly.comp (table.prod (pins_poly.comp row)))
  exact bool_and' (bool_and' nonempty negative) new

theorem stage_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => stage p.1 p.2) (encPair C C) S := by
  let x := fst (encPair C C) R
  let r := snd (encPair C C) R
  have catalogue := GuardPrivate.catalog_poly.comp ((CNF.computableInPolyTime_distinctVars encNat).comp (snd C C))
  have pool := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => useful p.1 r)
    catalogue (useful_poly.comp (x.fst'.prod r))
  exact (id'.prod tagged_poly).prod pool

theorem extend_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => extend p.1 p.2) (encPair P C) P := by
  let data := fst P C
  have combined := listAppend' data.fst'.fst' (snd P C)
  exact (combined.prod data.fst'.snd').prod data.snd'

theorem tick_poly : ComputableInPolyTime (fun p : Stage × CNF Nat => tick p.1 p.2) (encPair S C) C := by
  let front := fst S C
  let known := snd S C
  let input := encPair (encPair S C) P
  let fields := fst input R
  let row := snd input R
  have active := extend_poly.comp (front.fst'.prod known)
  have kept := contains fields.fst'.snd' row
  have fresh := rejects_poly.comp (fields.snd'.prod row)
  have check := bool_or' kept fresh
  have selections := filterWithInput (test := fun (p : (Stage × CNF Nat) × Plan) r => p.1.2.contains r || rejects p.2 r)
    (fst (encPair S C) P).fst'.snd' check
  exact (selections.comp (id'.prod active)).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close S C := by
  let pool := snd P C
  let fuel := (length_list R).comp pool
  exact (iterateWith_spec (step := tick) (id' (encIn := S)) fuel (const (encOut := C) []) tick_poly
    (fun p _ known => known.Sublist p.2)
    (fun _ => List.nil_sublist _) (fun p _ known _ _ => tick_sublist p known)
    (size := fun p => (C p.2).length) pool.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist R h)).1

theorem refutes_stage_poly : ComputableInPolyTime refutesStage S encBool := by
  have extended := extend_poly.comp ((fst P C).prod close_poly)
  exact (rejects_poly.comp (extended.prod (const (encOut := R) []))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] stage demands projected refutesStage

theorem refutes_with_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => refutesWith p.1 p.2)
    (encPair K R) encBool := by
  let table := (fst K R).snd'.snd'
  have rows := ComputableInPolyTime.comp (encIn := encPair K R) (encMid := G) (encOut := C)
    (f := demands) (g := fun p : Cache × Clause Nat => projected p.1 p.2) demands_poly projected_poly
  have prepared := stage_poly.comp (table.prod rows)
  exact (refutes_stage_poly.comp prepared).of_enc_eq (fun _ => rfl)

attribute [local irreducible] refutesWith prepare AffineHallDemands.attempt

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O := by
  let early := refutes_with_poly.comp (prepare_poly.prod (const (encOut := R) []))
  exact (early.ite (const (some false)) (AffineHallDemands.attempt_poly rank cap held width)).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (AffineHallDemands.solve_cnf_poly rank cap held width)

end CanonicalResidual.AffineHallDemands.PairFeedback
