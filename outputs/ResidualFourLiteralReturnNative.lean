import ResidualFourLiteralReturn
import ResidualThreeLiteralFeedback

namespace CanonicalResidual.FourLiteralReturn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ThreeLiteralClosure (Lit Clause alphabet ordered)
open BoundedInputResolution (learn opposite without)

set_option maxHeartbeats 1000000

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair R C
private abbrev M := encPair R L
private abbrev MS := encList M

private theorem orderedRows_poly : ComputableInPolyTime
    (fun p : Clause × CNF Nat => p.2.map (ordered p.1)) F C := by
  let I := encPair F R
  have normalize : ComputableInPolyTime (fun p : (Clause × CNF Nat) × Clause => ordered p.1.1 p.2) I R := by
    let chosen := (fst I L).snd'.prod (snd I L)
    exact filterWithInput (fst F R).fst' (PureSweep.contains_poly.comp chosen)
  exact mapWithInput (snd R C) normalize

theorem quartic_poly : ComputableInPolyTime quartic C C := by
  have alphabetPoly : ComputableInPolyTime alphabet C R :=
    (AutarkyProfile.dedup_poly L).comp (flatten L)
  have isFour : ComputableInPolyTime (fun r : Clause => r.length == 4) R B :=
    beq (length_list L) (const (encOut := encUnary) 4)
  have normalized := orderedRows_poly.comp (alphabetPoly.prod (BoundedInputResolution.learn_poly 1))
  exact ((filter isFour).comp normalized).of_enc_eq (fun _ => rfl)

private theorem rowMarks_poly : ComputableInPolyTime rowMarks R MS := by
  let I := encPair R L
  let key := (fst I L).snd'
  let other := snd I L
  have removed : ComputableInPolyTime (fun p : Clause × Lit => without p.2 p.1) I R :=
    filterWithInput (fst R L) (bool_not.comp (beq other key))
  exact mapWithInput id' (removed.prod (snd R L))

theorem marks_poly : ComputableInPolyTime marks C MS := by
  have scan := flatMapWithInput (f := fun (_ : CNF Nat) r => rowMarks r) id'
    (rowMarks_poly.comp (snd C R))
  exact ((AutarkyProfile.dedup_poly M).comp (scan.comp quartic_poly)).of_enc_eq (fun _ => rfl)

private theorem flipMark_poly : ComputableInPolyTime flipMark M M :=
  (fst R L).prod ((snd R L).fst'.prod (bool_not.comp (snd R L).snd'))

theorem read_poly : ComputableInPolyTime read MS C := by
  let I := encPair MS M
  have mate : ComputableInPolyTime (fun p : List Mark × Mark => p.1.contains (flipMark p.2)) I B := by
    have found := anyWithInput (test := fun (p : List Mark × Mark) q => flipMark p.2 == q)
      (fst MS M) (beq (flipMark_poly.comp (fst I M).snd') (snd I M))
    exact found.of_enc_eq (fun p => congrArg B (List.contains_eq_any_beq (l := p.1) (a := flipMark p.2)))
  have negative : ComputableInPolyTime (fun p : List Mark × Mark => !p.2.2.2) I B :=
    bool_not.comp (snd MS M).snd'.snd'
  have kept := filterWithInput (test := fun (pool : List Mark) p => !p.2.2 && pool.contains (flipMark p))
    (id' (encIn := MS)) (bool_and' negative mate)
  exact ((AutarkyProfile.dedup_poly R).comp ((map (fst R L)).comp kept)).of_enc_eq (fun _ => rfl)

theorem recover_poly : ComputableInPolyTime recover C C := read_poly.comp marks_poly

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' recover_poly

end CanonicalResidual.FourLiteralReturn
