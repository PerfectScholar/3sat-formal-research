import ResidualContextGroundSeparatorPairQuotient

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath ProjectionWidth
open ParityReach (Edge)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev F := encAffineEquation N
private abbrev M := encPair G C
private abbrev P := encPair N N
private abbrev A := encPair P C
private abbrev As := encList A
private abbrev J := encPair N L
private abbrev Js := encList J
private abbrev E := encPair C Js
private abbrev T := encPair Js M

set_option maxHeartbeats 1600000
attribute [local irreducible] Pair.observe Quotient.scan Quotient.evidence table applyTable
  prepare run Pair.solveCNF Feedback.Units.attempt Raw.decode

theorem scan_poly (rank cap held width : Nat) : ComputableInPolyTime (scan rank cap held width) M As := by
  let pins := snd M P
  let each := pins.prod (Pair.observe_poly rank cap held width)
  exact (mapWithInput (f := fun (s : Mixed) p => (p,observe rank cap held width (s,p)))
    (Pair.ordered_pairs_poly.comp Split.candidates_poly) each).of_enc_eq (fun _ => by rw [scan]; rfl)

theorem linked_poly : ComputableInPolyTime (fun p : Offer × Bool => linked p.1.1 p.1.2 p.2)
    (encPair A B) B := by
  let p := (fst A B).fst'
  let rows := (fst A B).snd'
  let flip := snd A B
  let first := cons' (p.fst'.prod (const (encOut := B) true))
    (cons' (p.snd'.prod flip) (const (encOut := R) []))
  let second := cons' (p.fst'.prod (const (encOut := B) false))
    (cons' (p.snd'.prod (bool_not.comp flip)) (const (encOut := R) []))
  have firstDenial : ComputableInPolyTime (fun p : Offer × Bool => deny p.1.1 (false,!p.2))
      (encPair A B) R := first.of_enc_eq (fun ⟨_,k⟩ => by cases k <;> rfl)
  exact bool_and' (contains rows firstDenial) (contains rows second)

theorem edges_of_poly : ComputableInPolyTime edgesOf A Js := by
  let p := (fst A B).fst'
  let flip := snd A B
  let good := filterWithInput (test := fun (offer : Offer) flip => linked offer.1 offer.2 flip)
    (const (encOut := encList B) [false,true]) linked_poly
  exact mapWithInput (f := fun (offer : Offer) flip => (offer.1.1,offer.1.2,flip)) good
    (p.fst'.prod (p.snd'.prod flip))

theorem summarize_poly : ComputableInPolyTime summarize As E := by
  have clauses : ComputableInPolyTime (fun xs : List Offer => xs.flatMap Prod.snd) As C :=
    flatMapWithInput id' (snd As A).snd'
  have links : ComputableInPolyTime (fun xs : List Offer => xs.flatMap edgesOf) As Js :=
    flatMapWithInput id' (edges_of_poly.comp (snd As A))
  exact clauses.prod links

theorem evidence_poly (rank cap held width : Nat) : ComputableInPolyTime (evidence rank cap held width) M E :=
  (summarize_poly.comp (scan_poly rank cap held width)).of_enc_eq (fun _ => by rw [evidence]; rfl)

theorem table_poly : ComputableInPolyTime (fun p : Mixed × List Edge => table p.1 p.2)
    (encPair M Js) Js := by
  let K := encPair C (encPair Ns Js)
  let old := fst M Js
  let ctx := Factor.incidence_graph_poly.comp old
  let names := Split.candidates_poly.comp old
  let ready := ctx.prod (names.prod (snd M Js))
  let src := fst K N
  let v := snd K N
  let tag := HornPair.assignmentAt_poly.comp (src.fst'.prod (src.snd'.snd'.prod v))
  have cache := mapWithInput (f := fun (data : CNF Nat × List Nat × List Edge) v =>
    (v,HornPair.assignmentAt data.1 data.2.2 v)) (snd C (encPair Ns Js)).fst' (v.prod tag)
  exact (cache.comp ready).of_enc_eq (fun _ => by rw [table]; rfl)

private theorem lookup_poly : ComputableInPolyTime (fun p : Table × Nat => CommonQuotient.lookup p.1 p.2)
    (encPair Js N) L := by
  let input := encPair Js N
  let name := snd Js N
  have found := findWithInput (test := fun (p : Table × Nat) (e : Edge) => e.1 == p.2)
    (fst Js N) (beq (snd input J).fst' (fst input J).snd')
  have tag := optionMapWithInput (f := fun _ (e : Edge) => e.2) found ((snd input J).snd')
  exact optionGetDWithInput tag (name.prod (const false))

theorem rename_row_poly : ComputableInPolyTime (fun p : Table × AffineEquation Nat => renameRow p.1 p.2)
    (encPair Js F) F := by
  let I := encPair Js F
  let row := snd Js F
  let names := encAffineEquation_vars_polyTime N row
  let rhs := encAffineEquation_rhs_polyTime N row
  let tag := lookup_poly.comp ((fst I N).fst'.prod (snd I N))
  have tags := mapWithInput (f := fun (p : Table × AffineEquation Nat) v => CommonQuotient.lookup p.1 v) names tag
  have positions := map (fst N B)
  have signs := mapToBitsWithInput (f := fun (_ : Clause Nat) (x : Literal Nat) => x.2)
    (id' (encIn := R)) (snd R L).snd'
  let signsPoly := XORSAT.computableInPolyTime_sum.comp signs
  let cost := fst R B
  let offset := bool_xor.comp ((snd R B).prod (signsPoly.comp cost))
  exact (encAffineEquation_mk_polyTime N (positions.comp cost) offset).comp (tags.prod rhs)

theorem rename_board_poly : ComputableInPolyTime (fun p : Table × XORSAT.System => renameBoard p.1 p.2)
    (encPair Js G) G := by
  let U := encPair Js G
  let job := (fst U F).fst'.prod (snd U F)
  let rows := mapWithInput (f := fun (p : Table × XORSAT.System) e => renameRow p.1 e)
    (snd Js G) (rename_row_poly.comp job)
  exact AffineRows.normalize_poly.comp ((AffineRows.labels_poly.prod (id' (encIn := G))).comp rows)

private theorem rename_literal_poly : ComputableInPolyTime (fun p : Table × Literal Nat =>
    SignedPropagationSubstitution.rename (CommonQuotient.lookup p.1) p.2) (encPair Js L) L := by
  let lit := snd Js L
  let tag := lookup_poly.comp ((fst Js L).prod lit.fst')
  exact (tag.fst'.prod (tag.snd'.ite (bool_not.comp lit.snd') lit.snd')).of_enc_eq
    (fun _ => by simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue])

private theorem rewrite_frame_poly : ComputableInPolyTime (fun p : Table × CNF Nat =>
    HornPair.clean (SignedPropagationSubstitution.rewrite (CommonQuotient.lookup p.1) p.2)) (encPair Js C) C := by
  let I := encPair Js R
  let J := encPair Js C
  let row := mapWithInput (f := fun (p : Table × Clause Nat) l =>
    SignedPropagationSubstitution.rename (CommonQuotient.lookup p.1) l) (snd Js R)
    (rename_literal_poly.comp ((fst I L).fst'.prod (snd I L)))
  let frame := mapWithInput (f := fun (p : Table × CNF Nat) r =>
    r.map (SignedPropagationSubstitution.rename (CommonQuotient.lookup p.1))) (snd Js C)
    (row.comp ((fst J R).fst'.prod (snd J R)))
  let clean := map (AutarkyProfile.dedup_poly L)
  exact clean.comp ((filter (bool_not.comp HornPair.tautology_poly)).comp frame)

theorem apply_table_poly : ComputableInPolyTime (fun p : Table × Mixed => applyTable p.1 p.2) T M := by
  let m := fst Js M
  let s := snd Js M
  exact ((rename_board_poly.comp (m.prod s.fst')).prod (rewrite_frame_poly.comp (m.prod s.snd'))).of_enc_eq
    (fun _ => by rw [applyTable]; rfl)

theorem prepare_poly (rank cap held width : Nat) : ComputableInPolyTime (prepare rank cap held width) M (encPair M Js) := by
  let s := fst M E
  let reports := snd M E
  let frame := listAppend' s.snd' reports.fst'
  let table := table_poly.comp (s.prod reports.snd')
  have process := (s.fst'.prod frame).prod table
  exact (process.comp ((id' (encIn := M)).prod (evidence_poly rank cap held width))).of_enc_eq
    (fun _ => by rw [prepare]; rfl)

theorem run_poly (rank cap held width : Nat) : ComputableInPolyTime (run rank cap held width) M M :=
  (apply_table_poly.comp (((snd M Js).prod (fst M Js)).comp (prepare_poly rank cap held width))).of_enc_eq
    (fun _ => by rw [run]; rfl)

private theorem written_value_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => writtenValue p.1 p.2)
    (encPair R N) B := by
  let U := encPair R N
  have hit := findWithInput (test := fun (p : Clause Nat × Nat) l => l.1 == p.2) (fst R N)
    (beq (snd U L).fst' (fst U L).snd')
  have bit := optionMapWithInput (f := fun (_ : Clause Nat × Nat) (l : Literal Nat) => l.2) hit (snd U L).snd'
  exact optionGetDWithInput bit (const false)

theorem recover_poly : ComputableInPolyTime (fun p : Table × Clause Nat => recover p.1 p.2)
    (encPair Js R) R := by
  let U := encPair Js R
  let vals := (fst U J).snd'
  let tag := snd U J
  let bit := written_value_poly.comp (vals.prod tag.snd'.fst')
  exact mapWithInput (f := fun (p : Table × Clause Nat) e =>
    (e.1,SignedPropagationSubstitution.signedValue (writtenValue p.2 e.2.1) e.2.2)) (fst Js R)
    (tag.fst'.prod (tag.snd'.snd'.ite (bool_not.comp bit) bit))

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M (encOption B) :=
  (Feedback.Units.attempt_poly rank cap held width).comp (run_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C (encOption B) :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Pair.solve_cnf_poly rank cap held width)
    ((attempt_poly rank cap held width).comp Raw.decode_poly)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient
