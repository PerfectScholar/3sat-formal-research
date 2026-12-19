import ResidualAffineHallDemands

namespace CanonicalResidual.AffineHallDemands

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin PinSummary.ExteriorScope SemanticSupport ProjectionWidth BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation (binaryFrame binary_frame_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev Ds := encList (encPair R encUnary)
private abbrev Rs := encList Vs
private abbrev N := encList encNat
private abbrev Q := GuardImplicationTable.encOracle
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev P := encPair G (encPair C C)
private abbrev O := encOption encBool

set_option maxHeartbeats 850000

private theorem class_pair_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × ChoicePair.Choice) × ChoiceMatching.Tag) × ChoiceMatching.Tag =>
      classPair p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair (encPair C V) T) T) encBool := by
  let front := fst (encPair (encPair C V) T) T
  let a := front.snd'
  let b := snd (encPair (encPair C V) T) T
  let colour := front.fst'.snd'
  have both := bool_and' (beq a.snd' colour) (beq b.snd' colour)
  have apart := bool_not.comp (beq a.fst'.fst' b.fst'.fst')
  have compatible := ChoicePath.compatible_poly.comp (front.fst'.fst'.prod (a.fst'.snd'.prod b.fst'.snd'))
  exact bool_or' (bool_not.comp (bool_and' both apart)) (bool_not.comp compatible)

private theorem class_safe_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List ChoiceMatching.Tag) × ChoicePair.Choice => classSafe p.1.1 p.1.2 p.2)
    (encPair (encPair C Ts) V) encBool := by
  let input := encPair (encPair C Ts) V
  let withA := encPair input T
  let front := fst withA T
  let fields := front.fst'
  have pair := class_pair_poly.comp
    (((fields.fst'.fst'.prod fields.snd').prod front.snd').prod (snd withA T))
  have each := allWithInput (test := fun (p : ((CNF Nat × List ChoiceMatching.Tag) × ChoicePair.Choice) × ChoiceMatching.Tag) b =>
    classPair p.1.1.1 p.1.2 p.2 b) (fst input T).fst'.snd' pair
  exact allWithInput (test := fun (p : (CNF Nat × List ChoiceMatching.Tag) × ChoicePair.Choice) a =>
    p.1.2.all (classPair p.1.1 p.2 a)) (fst (encPair C Ts) V).snd' each

theorem keep_labels_poly : ComputableInPolyTime
    (fun p : CNF Nat × List ChoiceMatching.Tag => keepLabels p.1 p.2) (encPair C Ts) Vs := by
  have colours := (AutarkyProfile.dedup_poly V).comp ((map (snd V V)).comp (snd C Ts))
  exact filterWithInput (test := fun (p : CNF Nat × List ChoiceMatching.Tag) c => classSafe p.1 p.2 c)
    colours class_safe_poly

theorem relabel_poly : ComputableInPolyTime
    (fun p : List ChoicePair.Choice × ChoiceMatching.Tag => relabel p.1 p.2) (encPair Vs T) T := by
  let row := snd Vs T
  let a := row.fst'
  let label := row.snd'
  let two := const (encIn := encPair Vs T) (encOut := encUnary) 2
  have even := (unary_mul' two label.fst').prod label.snd'
  have odd := (unary_add' (unary_mul' two a.fst') (const 1)).prod a.snd'
  exact a.prod ((contains (fst Vs T) label).ite even odd)

theorem menus_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => menus p.1 p.2) (encPair C C) Rs := by
  let withDomains := encPair C Ds
  let withTags := encPair withDomains Ts
  let ready := encPair withTags Vs
  let input := fst withDomains Ts
  let ts := snd withDomains Ts
  have safe := keep_labels_poly.comp (input.fst'.prod ts)
  let hold := fst ready T
  have coloured := mapWithInput (f := fun (p : ((CNF Nat × List ChoicePair.Domain) × List ChoiceMatching.Tag) × List ChoicePair.Choice) t =>
    relabel p.2 t) (fst withTags Vs).snd' (relabel_poly.comp (hold.snd'.prod (snd ready T)))
  have lists := ChoiceMatching.lists_poly.comp (coloured.prod (fst withTags Vs).fst'.snd')
  have tags := ChoiceMatching.tags_poly.comp ((fst C Ds).prod (ChoicePair.options_poly.comp (snd C Ds)))
  have program := lists.comp ((id'.prod safe).comp ((id'.prod tags).comp
    ((fst C C).prod ((zipIdx R).comp (snd C C)))))
  exact program.of_enc_eq (fun _ => rfl)

theorem refutes_menus_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => refutesMenus p.1 p.2) (encPair C C) encBool :=
  bool_not.comp (ChoiceMatching.decideMatch_poly.comp menus_poly)

private theorem negative_poly : ComputableInPolyTime negative C encBool := by
  have row : ComputableInPolyTime (fun r : Clause Nat => r.all fun l => !l.2) R encBool := by
    exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2) (id' (encIn := R))
      (bool_not.comp (snd R L).snd')
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => r.all fun l => !l.2) (id' (encIn := C))
    (row.comp (snd C R))

theorem consequence_table_poly : ComputableInPolyTime consequenceTable C C := by
  let stage := encPair C Q
  let input := fst stage R
  have catalog := GuardPrivate.catalog_poly.comp ((CNF.computableInPolyTime_distinctVars encNat).comp (fst C Q))
  have check := BinaryFrameMonomials.SharedProjection.clauseCheck_poly.comp (input.snd'.prod (snd stage R))
  have filtered := filterWithInput (test := fun (p : CNF Nat × GuardImplicationTable.Oracle) r =>
    BinaryFrameMonomials.SharedProjection.clauseCheck p.2 r) catalog check
  exact (negative_poly.ite id' (filtered.comp (id'.prod GuardImplicationTable.build_poly))).of_enc_eq (fun _ => rfl)

theorem prepare_poly : ComputableInPolyTime prepare M P := by
  have packed := (fst G C).prod binary_frame_poly
  exact (((fst G C).prod ((id'.prod consequence_table_poly).comp (snd G C))).comp packed).of_enc_eq (fun _ => rfl)

theorem projected_poly : ComputableInPolyTime
    (fun p : Cache × Clause Nat => projected p.1 p.2) (encPair P R) G := by
  let data := fst P R
  have rows := listAppend' data.fst' (AffineClauseVolume.deny_poly.comp (snd P R))
  have followed := rows.prod data.snd'.fst'
  have hidden := AffineAbsorption.hidden_poly.comp (id'.prod (const (encOut := N) []))
  have result := AffineRows.project_poly.comp ((fst G C).prod hidden)
  exact (result.comp followed).of_enc_eq (fun _ => rfl)

theorem demands_poly : ComputableInPolyTime demands G C := by
  let e := id' (encIn := AffineRows.encEqn)
  have odd := filter (encAffineEquation_rhs_polyTime encNat e)
  have clause := (map ((id' (encIn := encNat)).prod (const (encOut := encBool) true))).comp
    (encAffineEquation_vars_polyTime encNat e)
  exact (map clause).comp odd

private def refutesInput (p : Cache × Clause Nat) : CNF Nat × CNF Nat :=
  (p.1.2.2,demands (projected p.1 p.2))

attribute [local irreducible] menus demands projected refutesMenus

private theorem refutes_input_poly : ComputableInPolyTime refutesInput (encPair P R) (encPair C C) := by
  have need := ComputableInPolyTime.comp (encIn := encPair P R) (encMid := G) (encOut := C)
    (f := demands) (g := fun p : Cache × Clause Nat => projected p.1 p.2) demands_poly projected_poly
  let table := (fst P R).snd'.snd'
  exact (table.prod need).of_enc_eq (fun _ => rfl)

theorem refutes_poly : ComputableInPolyTime
    (fun p : Cache × Clause Nat => refutes p.1 p.2) (encPair P R) encBool := by
  have program := ComputableInPolyTime.comp (encIn := encPair P R) (encMid := encPair C C) (encOut := encBool)
    (f := fun p : CNF Nat × CNF Nat => refutesMenus p.1 p.2) (g := refutesInput) refutes_menus_poly refutes_input_poly
  exact program.of_enc_eq (fun _ => rfl)

attribute [local irreducible] refutes

theorem prune_with_poly : ComputableInPolyTime
    (fun p : Cache × Mixed => pruneWith p.1 p.2) (encPair P M) M := by
  let arg := encPair P M
  let fields := fst arg R
  let r := snd arg R
  have width := decide_eq' ((length_list L).comp r) (const (encOut := encUnary) 3)
  have result := refutes_poly.comp (fields.fst'.prod r)
  have keep : ComputableInPolyTime (fun p : (Cache × Mixed) × Clause Nat => !drop p.1.1 p.2)
      (encPair arg R) encBool := by
    apply (width.ite (bool_not.comp result) (const (encOut := encBool) true)).of_enc_eq
    intro p
    change encBool (!drop p.1.1 p.2) =
      encBool (if Decidable.decide (p.2.length = 3) = true then !refutes p.1.1 p.2 else true)
    by_cases ternary : p.2.length = 3 <;> simp [drop,ternary]
  have filtered := filterWithInput (test := fun (p : Cache × Mixed) r => !drop p.1 r) (snd P M).snd' keep
  exact (snd P M).fst'.prod filtered

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O := by
  let data := prepare_poly.prod (id' (encIn := M))
  let early := refutes_poly.comp ((fst P M).prod (const (encOut := R) []))
  let finish := (FixedPoint.attempt_poly rank cap held width).comp prune_with_poly
  exact ((early.ite (const (some false)) finish).comp data).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (FixedPoint.solve_cnf_poly rank cap held width)

end CanonicalResidual.AffineHallDemands
