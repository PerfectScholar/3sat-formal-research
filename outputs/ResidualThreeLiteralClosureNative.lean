import ResidualThreeLiteralClosure

namespace CanonicalResidual.ThreeLiteralClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair R C
private abbrev I := encPair F C
private abbrev J := encPair R L
private abbrev K := encPair J L
private abbrev Z := encPair K L

private theorem alphabet_poly : ComputableInPolyTime alphabet C R :=
  (AutarkyProfile.dedup_poly L).comp (flatten L)

private theorem ordered_poly :
    ComputableInPolyTime (fun p : Clause × Clause => ordered p.1 p.2) (encPair R R) R := by
  let input := encPair R R
  exact filterWithInput
    (test := fun (p : Clause × Clause) l => p.2.contains l) (fst R R)
    (PureSweep.contains_poly.comp ((fst input L).snd'.prod (snd input L)))

private theorem words_poly : ComputableInPolyTime words R C := by
  let x := (fst K L).fst'.snd'
  let y := (fst K L).snd'
  let z := snd K L
  have triple : ComputableInPolyTime (fun p : ((Clause × Lit) × Lit) × Lit => [p.1.1.2,p.1.2,p.2]) Z R :=
    cons' x (cons' y (cons' z (const [])))
  have pair : ComputableInPolyTime (fun p : (Clause × Lit) × Lit => [[p.1.2,p.2]]) K C :=
    cons' (cons' (fst J L).snd' (cons' (snd J L) (const []))) (const [])
  have triples := mapWithInput (f := fun (p : (Clause × Lit) × Lit) z => [p.1.2,p.2,z])
    (fst J L).fst' triple
  have body := listAppend' pair triples
  have pairs := flatMapWithInput (f := fun (p : Clause × Lit) y => [[p.2,y]] ++ p.1.map fun z => [p.2,y,z])
    (fst R L) body
  have singleton : ComputableInPolyTime (fun p : Clause × Lit => [[p.2]]) J C :=
    cons' (cons' (snd R L) (const [])) (const [])
  have nonempty := flatMapWithInput
    (f := fun (letters : Clause) x => [[x]] ++ letters.flatMap fun y => [[x,y]] ++ letters.map fun z => [x,y,z])
    id' (listAppend' singleton pairs)
  exact listAppend' (const ([[]] : CNF Nat)) nonempty

theorem catalog_poly : ComputableInPolyTime catalog R C := by
  have all := mapWithInput (f := ordered) words_poly ordered_poly
  exact (AutarkyProfile.dedup_poly R).comp all

theorem frame_poly : ComputableInPolyTime frame C F :=
  ((id'.prod catalog_poly).comp alphabet_poly).of_enc_eq (fun _ => rfl)

private theorem contains_row_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause => p.1.contains p.2) (encPair C R) B := by
  let pair := encPair C R
  have any := anyWithInput (test := fun (p : CNF Nat × Clause) r => p.2 == r) (fst C R)
    (beq (fst pair R).snd' (snd pair R))
  exact any.of_enc_eq fun p => congrArg B (List.contains_eq_any_beq (l := p.1) (a := p.2))

theorem keep_poly :
    ComputableInPolyTime (fun p : Frame × CNF Nat => keep p.1 p.2) I C := by
  have mapped := mapWithInput (f := fun (p : Frame × CNF Nat) r => ordered p.1.1 r)
    (snd F C) (ordered_poly.comp ((fst I R).fst'.fst'.prod (snd I R)))
  let common := encPair F C
  have take : ComputableInPolyTime
      (fun p : Frame × CNF Nat => p.1.2.filter p.2.contains) common C :=
    filterWithInput (test := fun (p : Frame × CNF Nat) r => p.2.contains r) (fst F C).snd'
      (contains_row_poly.comp ((fst common R).snd'.prod (snd common R)))
  exact (take.comp ((fst F C).prod mapped)).of_enc_eq (fun _ => rfl)

theorem step_poly :
    ComputableInPolyTime (fun p : Frame × CNF Nat => step p.1 p.2) I C :=
  keep_poly.comp ((fst F C).prod ((BoundedInputResolution.learn_poly 1).comp (snd F C)))

theorem run_poly :
    ComputableInPolyTime (fun p : Frame × CNF Nat => run p.1 p.2) I C := by
  let scope := (fst F C).snd'
  have count := (length_list R).comp scope
  have program := (iterateWith_spec (fst F C) count keep_poly step_poly
    (fun p _ g => g.Sublist p.1.2)
    (fun _ => List.filter_sublist)
    (fun p _ g _ _ => step_sublist p.1 g)
    (size := fun p : Frame × CNF Nat => (C p.1.2).length)
    scope.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist R h)).1
  exact program.of_enc_eq (fun _ => rfl)

theorem closure_poly : ComputableInPolyTime closure C C :=
  (run_poly.comp (frame_poly.prod id')).of_enc_eq (fun _ => rfl)

theorem enrich_poly : ComputableInPolyTime enrich C C :=
  listAppend' id' closure_poly

end CanonicalResidual.ThreeLiteralClosure

