import ResidualFourLiteralCollapse
import ResidualFourLiteralReturnNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.FourLiteralCollapse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ThreeLiteralClosure (Lit alphabet ordered)
open FourLiteralReturn (Mark rowMarks flipMark read)

set_option maxHeartbeats 1100000

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev M := encPair R L
private abbrev MS := encList M
private abbrev W := encPair N N
private abbrev P := encPair C W
private abbrev I := encPair C N

theorem normal_poly : ComputableInPolyTime normal C C := by
  let F := encPair R C
  let G := encPair F R
  have alphabetPoly : ComputableInPolyTime alphabet C R :=
    (AutarkyProfile.dedup_poly L).comp (flatten L)
  have orderPoly : ComputableInPolyTime (fun p : (Row × CNF Nat) × Row => ordered p.1.1 p.2) G R := by
    let query := (fst G L).snd'.prod (snd G L)
    exact filterWithInput (fst F R).fst' (PureSweep.contains_poly.comp query)
  have normalize := mapWithInput (f := fun (p : Row × CNF Nat) r => ordered p.1 r) (snd R C) orderPoly
  exact (normalize.comp (alphabetPoly.prod id')).of_enc_eq (fun _ => rfl)

private theorem isFour_poly : ComputableInPolyTime (fun r : Row => r.length == 4) R B :=
  beq (length_list L) (const (encOut := encUnary) 4)

theorem rowMarks_poly : ComputableInPolyTime rowMarks R MS := by
  let Q := encPair R L
  have erased : ComputableInPolyTime (fun p : Row × Lit => BoundedInputResolution.without p.2 p.1) Q R :=
    filterWithInput (fst R L) (bool_not.comp (beq (snd Q L) (fst Q L).snd'))
  exact mapWithInput id' (erased.prod (snd R L))

private theorem pool_poly : ComputableInPolyTime pool C MS := by
  have all := flatMapWithInput (f := fun (_ : CNF Nat) r => rowMarks r) (filter isFour_poly)
    (rowMarks_poly.comp (snd C R))
  exact ((AutarkyProfile.dedup_poly M).comp all).of_enc_eq (fun _ => rfl)

private theorem replaceable_poly : ComputableInPolyTime (fun p : List Mark × Row => replaceable p.1 p.2)
    (encPair MS R) B := by
  let D := encPair MS R
  have oppositeMark : ComputableInPolyTime flipMark M M :=
    (fst R L).prod ((snd R L).fst'.prod (bool_not.comp (snd R L).snd'))
  let data := (fst D M).fst'.prod (oppositeMark.comp (snd D M))
  let E := encPair MS M
  have lookup : ComputableInPolyTime (fun p : List Mark × Mark => p.1.contains p.2) E B := by
    have hit := anyWithInput (test := fun (p : List Mark × Mark) m => p.2 == m) (fst MS M)
      (beq (fst E M).snd' (snd E M))
    exact hit.of_enc_eq (fun p => congrArg B (List.contains_eq_any_beq (l := p.1) (a := p.2)))
  have paired := anyWithInput (test := fun (p : List Mark × Row) m => p.1.contains (flipMark m))
    (rowMarks_poly.comp (snd MS R)) (lookup.comp data)
  exact (bool_and' (isFour_poly.comp (snd MS R)) paired).of_enc_eq (fun _ => rfl)

theorem compact_poly : ComputableInPolyTime compact C C := by
  let F := encPair MS C
  have retained : ComputableInPolyTime (fun p : List Mark × CNF Nat => p.2.filter (fun r => !replaceable p.1 r)) F C := by
    let readRow := (fst F R).fst'.prod (snd F R)
    exact filterWithInput (snd MS C) (bool_not.comp (replaceable_poly.comp readRow))
  have both := listAppend' retained (FourLiteralReturn.read_poly.comp (fst MS C))
  exact (both.comp ((pool_poly.prod id').comp normal_poly)).of_enc_eq (fun _ => rfl)

theorem projected_poly : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => projected p.1 p.2.1 p.2.2) P C := by
  let ends := snd C W
  have first := BoundedPivot.output_poly.comp ((fst C W).prod ends.fst')
  have second := BoundedPivot.output_poly.comp (first.prod ends.snd')
  exact (compact_poly.comp second).of_enc_eq (fun _ => rfl)

private theorem pairs_poly : ComputableInPolyTime pairs C (encList W) := by
  have fixed : ComputableInPolyTime (fun (p : List Nat × Nat) => p.1.map (p.2,·)) (encPair V N) (encList W) :=
    mapWithInput (fst V N) ((fst (encPair V N) N).snd'.prod (snd (encPair V N) N))
  have all := flatMapWithInput (f := fun (ns : List Nat) p => ns.map (p,·)) id' fixed
  exact (all.comp (CNF.computableInPolyTime_distinctVars encNat)).of_enc_eq (fun _ => rfl)

private theorem admits_poly : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => admits p.1 p.2) P B := by
  have width : ComputableInPolyTime withinThree C B := by
    unfold withinThree
    fun_prop
  let len := length_list R
  let condition := bool_and' (unary_lt' (len.comp (snd C C)) (len.comp (fst C C))) (width.comp (snd C C))
  exact (condition.comp ((fst C W).prod projected_poly)).of_enc_eq (fun _ => rfl)

theorem pick_poly : ComputableInPolyTime pick C (encOption W) :=
  findWithInput (test := admits) pairs_poly admits_poly

attribute [local irreducible] pick projected in
theorem reduce_poly : ComputableInPolyTime reduce C C :=
  (optionElimWithInput (body := fun (f : CNF Nat) p => projected f p.1 p.2) pick_poly id' projected_poly).of_enc_eq
    (fun _ => by unfold reduce; rfl)

end CanonicalResidual.FourLiteralCollapse
