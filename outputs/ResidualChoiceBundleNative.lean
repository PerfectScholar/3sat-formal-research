import ResidualChoiceBundleSelection
import ResidualChoiceHallInducedNative
import ResidualChoiceDeficitNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev N := encUnary
private abbrev O := encOptionLabel
private abbrev C := encSum encNat encVertex
private abbrev M := encPair N O
private abbrev G := encPair N (encOption N)
private abbrev EP := encPair M M
private abbrev MS := encList M
private abbrev PS := encList EP
private abbrev GS := encList G
private abbrev CB := encList C
private abbrev BS := encList CB
private abbrev NS := encList N
private abbrev Data := encPair (encPair MS PS) CB
private abbrev DG := encPair Data G

abbrev encFamily := encList (encPair G BS)

private theorem owner_poly : ComputableInPolyTime owner EP G :=
  (fst M M).fst'.prod ((optionSome N).comp (snd M M).fst')

private theorem rows_poly : ComputableInPolyTime rows G NS := by
  have tail := optionElimWithInput (body := fun (_ : Group) r => [r])
    (snd N (encOption N)) (const (encOut := NS) []) (cons' (snd G N) (const []))
  exact (cons' (fst N (encOption N)) tail).of_enc_eq (by
    rintro ⟨i,_ | j⟩ <;> rfl)

private theorem paired_poly : ComputableInPolyTime paired Q GS :=
  (AutarkyProfile.dedup_poly G).comp ((ComputableInPolyTime.map owner_poly).comp pool_poly)

private theorem allGroupRows_poly :
    ComputableInPolyTime (fun gs : List Group => gs.flatMap rows) GS NS :=
  flatMapWithInput (f := fun (_ : List Group) g => rows g) id' (rows_poly.comp (snd GS G))

theorem groups_poly : ComputableInPolyTime groups Q GS := by
  have size := (length_list (encList encVertex)).comp ((id' (encIn := Q)).fst'.fst')
  have ids := ComputableInPolyTime.range.comp size
  let shape := encPair GS NS
  let state := encPair shape NS
  let p := fst state N
  have absent := bool_not.comp (contains p.fst'.snd' (snd state N))
  have remaining := filterWithInput
    (test := fun (u : (List Group × List Nat) × List Nat) (i : Nat) => !u.1.2.contains i)
    (snd shape NS) absent
  have single := (id' (encIn := N)).prod (const (encOut := encOption N) none)
  have built := listAppend' (fst shape NS).fst' ((ComputableInPolyTime.map single).comp remaining)
  have saved := ((fst GS NS).prod (allGroupRows_poly.comp (fst GS NS))).prod (snd GS NS)
  exact built.comp (saved.comp (paired_poly.prod ids))

theorem wellGrouped_poly : ComputableInPolyTime wellGrouped Q encBool :=
  (distinct_poly N).comp (allGroupRows_poly.comp groups_poly)

private theorem color_poly : ComputableInPolyTime markColor M C := (snd N O).snd'

private theorem palette_poly : ComputableInPolyTime palette MS CB :=
  (AutarkyProfile.dedup_poly C).comp (ComputableInPolyTime.map color_poly)

private theorem colorsAt_poly :
    ComputableInPolyTime (fun p : Targets OptionLabel × Nat => colorsAt p.1 p.2)
      (encPair MS N) CB := by
  let data := fst (encPair MS N) M
  let a := snd (encPair MS N) M
  have selected := filterWithInput (test := fun (p : Targets OptionLabel × Nat) (a : Mark) => a.1 == p.2)
    (fst MS N) (beq a.fst' data.snd')
  exact (AutarkyProfile.dedup_poly C).comp ((ComputableInPolyTime.map color_poly).comp selected)

private theorem canonical_poly :
    ComputableInPolyTime (fun p : List Color × (Color × Color) => canonical p.1 p.2.1 p.2.2)
      (encPair CB (encPair C C)) CB := by
  let ctx := encPair CB (encPair C C)
  let p := (fst ctx C).snd'
  let c := snd ctx C
  exact filterWithInput (test := fun (p : List Color × (Color × Color)) (c : Color) =>
    (c == p.2.1) || (c == p.2.2))
    (fst CB (encPair C C)) (bool_or' (beq c p.fst') (beq c p.snd'))

private theorem partners_poly :
    ComputableInPolyTime (fun p : (List Color × List Color) × Color =>
      (p.1.2.filter (fun b => b != p.2)).map (canonical p.1.1 p.2))
      (encPair (encPair CB CB) C) BS := by
  let input := encPair (encPair CB CB) C
  let args := fst input C
  let b := snd input C
  have keep := bool_not.comp (beq b args.snd')
  have right := filterWithInput (test := fun (p : (List Color × List Color) × Color) b => b != p.2)
    (fst (encPair CB CB) C).snd' keep
  exact mapWithInput (f := fun (p : (List Color × List Color) × Color) b => canonical p.1.1 p.2 b)
    right (canonical_poly.comp (args.fst'.fst'.prod (args.snd'.prod b)))

private theorem crossed_poly :
    ComputableInPolyTime (fun p : (List Color × List Color) × List Color => crossed p.1.1 p.1.2 p.2)
      (encPair (encPair CB CB) CB) BS := by
  let input := encPair (encPair CB CB) CB
  let args := fst input C
  let a := snd input C
  have one := partners_poly.comp ((args.fst'.fst'.prod args.snd').prod a)
  exact flatMapWithInput
    (f := fun (p : (List Color × List Color) × List Color) a =>
      (p.2.filter (fun b => b != a)).map (canonical p.1.1 a))
    (fst (encPair CB CB) CB).snd' one

private theorem doubles_poly :
    ComputableInPolyTime (fun p : Plan × Group => doubles p.1 p.2) (encPair PS G) BS := by
  let args := fst (encPair PS G) EP
  let e := snd (encPair PS G) EP
  have matching := filterWithInput (test := fun (p : Plan × Group) (e : Pair) => owner e == p.2)
    (fst PS G) (beq (owner_poly.comp e) args.snd')
  have single := cons' (color_poly.comp (fst M M)) (const (encOut := CB) [])
  exact (ComputableInPolyTime.map single).comp matching

private theorem localBundles_poly :
    ComputableInPolyTime (fun p : ((Targets OptionLabel × Plan) × List Color) × Group =>
      localBundles p.1.1.1 p.1.1.2 p.1.2 p.2) DG BS := by
  let base := fst Data G
  let group := snd Data G
  have single := cons' (id' (encIn := C)) (const (encOut := CB) [])
  have none := (ComputableInPolyTime.map single).comp
    (colorsAt_poly.comp (base.fst'.fst'.prod group.fst'))
  let env := fst DG N
  let j := snd DG N
  have left := colorsAt_poly.comp (env.fst'.fst'.fst'.prod env.snd'.fst')
  have right := colorsAt_poly.comp (env.fst'.fst'.fst'.prod j)
  have disjoint := crossed_poly.comp ((env.fst'.snd'.prod left).prod right)
  have pairs := doubles_poly.comp (env.fst'.fst'.snd'.prod env.snd')
  have yes := listAppend' pairs disjoint
  have cases := optionElimWithInput
    (body := fun (p : ((Targets OptionLabel × Plan) × List Color) × Group) j =>
      doubles p.1.1.2 p.2 ++ crossed p.1.2 (colorsAt p.1.1.1 p.2.1) (colorsAt p.1.1.1 j))
    group.snd' none yes
  have normalize := (AutarkyProfile.dedup_poly CB).comp cases
  exact normalize.of_enc_eq (by rintro ⟨catalog,⟨i,_ | j⟩⟩ <;> rfl)

set_option maxHeartbeats 600000 in
theorem family_poly : ComputableInPolyTime family Q encFamily := by
  let input := encPair Data GS
  let g := snd input G
  have row := g.prod (localBundles_poly.comp ((fst input G).fst'.prod g))
  have assemble := mapWithInput
    (f := fun (p : ((Targets OptionLabel × Plan) × List Color) × List Group) g =>
      (g,localBundles p.1.1.1 p.1.1.2 p.1.2 g)) (snd Data GS) row
  have catalog := ((fst MS PS).prod (snd MS PS)).prod (palette_poly.comp (fst MS PS))
  have data := catalog.comp (marked_poly.prod pool_poly)
  exact assemble.comp (data.prod groups_poly)

theorem fromThreeSAT_grouped (f : CNF Nat) :
    wellGrouped (HallProbe.Induced.fromThreeSAT f) = true := by
  obtain ⟨shape,separated,_⟩ := HallProbe.Induced.fromThreeSAT_shape f
  have aligned : RowAligned (HallProbe.Induced.fromThreeSAT f) := by
    unfold HallProbe.Induced.fromThreeSAT HallProbe.Induced.trim
    exact project_aligned (labeled_aligned _) _
  exact wellGrouped_aligned shape aligned separated

theorem fromThreeSAT_exact (f : CNF Nat) :
    f ∈ ThreeSAT ↔ Packable (family (HallProbe.Induced.fromThreeSAT f)) :=
  (HallProbe.Induced.fromThreeSAT_exact f).trans
    (family_exact (HallProbe.Induced.fromThreeSAT_shape f).1 (fromThreeSAT_grouped f)).symm

set_option maxHeartbeats 900000 in
theorem P_eq_NP_of_packable_decider (solve : Family → Bool)
    (cost : ComputableInPolyTime solve encFamily encBool)
    (correct : ∀ cells, solve cells = true ↔ Packable cells)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let compile (f : CNF Nat) := family (HallProbe.Induced.fromThreeSAT f)
  have reduction : ComputableInPolyTime compile encCNF encFamily :=
    ComputableInPolyTime.comp' (f := family) (g := HallProbe.Induced.fromThreeSAT)
      family_poly HallProbe.Induced.fromThreeSAT_poly
  have machine : ComputableInPolyTime (fun f => solve (compile f)) encCNF encBool :=
    ComputableInPolyTime.comp' (f := solve) (g := compile) cost reduction
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => solve (compile f),machine,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans (correct (compile f)).symm

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection
