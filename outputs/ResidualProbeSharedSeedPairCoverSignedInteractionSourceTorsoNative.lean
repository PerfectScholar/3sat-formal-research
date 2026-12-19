import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorso

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FactoredRewrite.Partial.Closure
open SourceBackdoor (Names)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev Cs := encList C
private abbrev OC := encOption C
private abbrev Reports := encList OC
private abbrev OB := encOption B
private abbrev K := encPair C Ns
private abbrev Waves := encPair Ns Cs
private abbrev Inputs := encPair C K

set_option maxHeartbeats 1450000

private theorem branch_poly : ComputableInPolyTime (fun p : (CNF Nat × Names) × List Bool =>
    SourceBackdoor.branch p.1.1 p.1.2 p.2) (encPair K encBits) C := by
  let q := fst K encBits
  let bits := bitsToList.comp (snd K encBits)
  let pins := (ComputableInPolyTime.zip N B).comp (q.snd'.prod bits)
  exact SemanticSupport.FloodClosure.restrictList_poly.comp (q.fst'.prod pins)

attribute [local irreducible] SourceBackdoor.branch

theorem bodies_poly : ComputableInPolyTime (fun p : CNF Nat × Names => bodies p.1 p.2) K Cs :=
  mapWithInput (f := fun (p : CNF Nat × Names) word => SourceBackdoor.branch p.1 p.2 word)
    SourceBackdoor.words_poly branch_poly

attribute [local irreducible] ComputableInPolyTime encPair encList TwoSAT.solve in
theorem phase_yes_poly :
    ComputableInPolyTime (fun p : List (CNF Nat) × List Lit => phaseYes p.1 p.2) (encPair Cs R) B := by
  let cfg := fst (encPair Cs R) C
  let body := snd (encPair Cs R) C
  have pinned : ComputableInPolyTime
      (fun p : (List (CNF Nat) × List Lit) × CNF Nat => p.2.restrictList p.1.2)
      (encPair (encPair Cs R) C) C :=
    (SemanticSupport.FloodClosure.restrictList_poly.comp (body.prod cfg.snd')).of_enc_eq (fun _ => rfl)
  have run : ComputableInPolyTime (fun p : (List (CNF Nat) × List Lit) × CNF Nat =>
      TwoSAT.solve (p.2.restrictList p.1.2)) (encPair (encPair Cs R) C) B :=
    (TwoSAT.computableInPolyTime_solve.comp pinned).of_enc_eq (fun _ => rfl)
  exact anyWithInput (test := fun (p : List (CNF Nat) × List Lit) body => TwoSAT.solve (body.restrictList p.2))
    (fst Cs R) run

private theorem pins_poly : ComputableInPolyTime (fun ps : Names =>
    (Cslib.BitString.enumList (min ps.length 2)).map (ps.zip ·)) Ns (encList R) := by
  have count := unary_min' (length_list N) (const 2)
  have bound : PolyBounded (fun ps : Names => (Ns ps).length) (fun ps => 2 ^ min ps.length 2) :=
    (PolyBounded.const 4).mono fun ps => Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
  have words := bitsEnumList_of_polyBounded count bound
  let asn := (ComputableInPolyTime.zip N B).comp ((fst Ns encBits).prod (bitsToList.comp (snd Ns encBits)))
  exact mapWithInput (f := fun (ps : Names) word => ps.zip word) words asn

private theorem deny_poly : ComputableInPolyTime deny R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

attribute [local irreducible] phaseYes deny

theorem summarize_poly : ComputableInPolyTime (fun p : Names × List (CNF Nat) => summarize p.1 p.2)
    Waves C := by
  let p := fst Waves R
  let pins := snd Waves R
  let words := pins_poly.comp (fst Ns Cs)
  have rejects : ComputableInPolyTime (fun k : (Names × List (CNF Nat)) × List Lit =>
      !(phaseYes k.1.2 k.2)) (encPair Waves R) B :=
    (bool_not.comp (phase_yes_poly.comp (p.snd'.prod pins))).of_enc_eq (fun _ => rfl)
  have denied := filterWithInput (test := fun (p : Names × List (CNF Nat)) (pins : List Lit) =>
    !(phaseYes p.2 pins)) words rejects
  exact ((map deny_poly).comp denied).of_enc_eq (fun _ => rfl)

theorem binary_rows_poly : ComputableInPolyTime binaryRows C C := by
  let len := (length_list L).comp (snd C R)
  exact filterWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
    id' (unary_le' len (const 2))

private theorem distinct_vars_poly : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C Ns :=
  CNF.computableInPolyTime_distinctVars encNat

theorem regions_poly : ComputableInPolyTime regions C Ss :=
  discover_poly.comp ((id' (encIn := C)).prod distinct_vars_poly)

theorem boundary_poly : ComputableInPolyTime (fun p : Names × Names => boundary p.1 p.2) (encPair Ns Ns) Ns := by
  let input := fst (encPair Ns Ns) N
  let v := snd (encPair Ns Ns) N
  exact filterWithInput (test := fun (p : Names × Names) v => p.1.contains v)
    (snd Ns Ns) (contains input.fst' v)

theorem interior_poly : ComputableInPolyTime (fun p : Names × Names => interior p.1 p.2) (encPair Ns Ns) Ns := by
  let input := fst (encPair Ns Ns) N
  let v := snd (encPair Ns Ns) N
  exact filterWithInput (test := fun (p : Names × Names) v => !p.1.contains v)
    (snd Ns Ns) (bool_not.comp (contains input.fst' v))

attribute [local irreducible] interior bodies summarize SourceBackdoor.choose

private theorem packet_data_poly : ComputableInPolyTime (fun q : CNF Nat × Names =>
    if q.2.length ≤ 2 then (SourceBackdoor.choose q.1).map (fun xs => summarize q.2 (bodies q.1 (interior q.2 xs)))
    else none) K OC := by
  let q := fst K Ns
  let picked := snd K Ns
  let p := q.snd'
  let body := bodies_poly.comp (q.fst'.prod (interior_poly.comp (p.prod picked)))
  have evaluate : ComputableInPolyTime (fun q : (CNF Nat × Names) × Names =>
      summarize q.1.2 (bodies q.1.1 (interior q.1.2 q.2))) (encPair K Ns) C :=
    (summarize_poly.comp (p.prod body)).of_enc_eq (fun _ => rfl)
  let choose := SourceBackdoor.choose_poly.comp (fst C Ns)
  let propose := optionMapWithInput (f := fun (q : CNF Nat × Names) xs =>
    summarize q.2 (bodies q.1 (interior q.2 xs))) choose evaluate
  let size := (length_list N).comp (snd C Ns)
  exact ((unary_le' size (const 2)).ite propose (const none)).of_enc_eq
    (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] boundary

theorem packet_poly : ComputableInPolyTime (fun p : Setup × Names => packet p.1 p.2)
    (encPair K Ns) OC := by
  let q := fst K Ns
  let s := snd K Ns
  exact (packet_data_poly.comp ((TwoTerminal.localRows_poly.comp (q.fst'.prod s)).prod
    (boundary_poly.comp (q.snd'.prod s)))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] packet regions

theorem build_poly : ComputableInPolyTime build K Reports :=
  mapWithInput (f := packet) (regions_poly.comp (fst C Ns)) packet_poly

private theorem unwrap_poly : ComputableInPolyTime (Option.toList (α := CNF Nat)) OC Cs := by
  let item := snd OC C
  have some : ComputableInPolyTime (fun p : Option (CNF Nat) × CNF Nat => [p.2]) (encPair OC C) Cs :=
    cons' item (const [])
  exact (optionElimWithInput (body := fun (_ : Option (CNF Nat)) f => [f]) id' (const []) some).of_enc_eq
    (fun p => by cases p <;> rfl)

theorem assemble_poly : ComputableInPolyTime (fun p : CNF Nat × List (Option (CNF Nat)) =>
    assemble p.1 p.2) (encPair C Reports) C := by
  have kept : ComputableInPolyTime (fun ps : List (Option (CNF Nat)) => ps.filterMap id) Reports Cs :=
    (flatMapWithInput (f := fun (_ : List (Option (CNF Nat))) x => x.toList)
      id' (unwrap_poly.comp (snd Reports OC))).of_enc_eq (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  have flatten : ComputableInPolyTime (fun xs : List (CNF Nat) => xs.flatten) Cs C :=
    (flatMapWithInput (f := fun (_ : List (CNF Nat)) x => x) id' (snd Cs C)).of_enc_eq
      (fun _ => by simp only [List.flatMap_id', C,encCNF])
  exact listAppend' (fst C Reports) (flatten.comp (kept.comp (snd C Reports)))

attribute [local irreducible] assemble build

theorem compile_parts_poly : ComputableInPolyTime (fun p : CNF Nat × Setup => compileParts p.1 p.2) Inputs OC := by
  let batch := encPair C Reports
  have good : ComputableInPolyTime (fun p : CNF Nat × List (Option (CNF Nat)) => p.2.all Option.isSome)
      batch B := allWithInput (test := fun (_ : CNF Nat × List (Option (CNF Nat))) p => p.isSome)
    (snd C Reports) ((snd batch OC).optionIsSome)
  let yes := (optionSome C).comp assemble_poly
  let reports := (fst C K).prod (build_poly.comp (snd C K))
  exact ((good.ite yes (const none)).comp reports).of_enc_eq (fun _ => rfl)

attribute [local irreducible] compileParts binaryRows

theorem compile_poly : ComputableInPolyTime compile C OC := by
  let rs := fst C C
  let ts := snd C C
  let pair := binary_rows_poly.prod ternary_poly
  have check : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      compileParts p.1 (p.2,p.1.distinctVars)) (encPair C C) OC :=
    (compile_parts_poly.comp (rs.prod (ts.prod (distinct_vars_poly.comp rs)))).of_enc_eq (fun _ => rfl)
  exact ((computableInPolyTime_all_length_le 3).ite (check.comp pair) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] compile TwoSAT.solve

theorem attempt_poly : ComputableInPolyTime attempt C OB :=
  optionMapWithInput (f := fun (_ : CNF Nat) g => TwoSAT.solve g) compile_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd C C))

attribute [local irreducible] ComputableInPolyTime encList encPair SourceBackdoor.fromSAT attempt in
theorem from_sat_poly (oldCap : Nat) : ComputableInPolyTime (fromSAT oldCap) C OB :=
  (BinaryTorsoPath.Mixed.orElse_poly attempt_poly (SourceBackdoor.from_sat_poly oldCap)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
