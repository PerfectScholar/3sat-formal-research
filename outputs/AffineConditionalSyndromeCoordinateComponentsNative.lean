import AffineConditionalSyndromeCoordinateComponents

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConflictTransversal (encVertex)

set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev NS := encList N
private abbrev W := encBits
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev P := encPair B U
private abbrev F := Cover.encFamily
private abbrev C := encSum N encVertex
private abbrev Cell := encPair (encPair U (encOption U)) (encList (encList C))
private abbrev FS := encList F
private abbrev O := encOption B

private theorem supportWord_poly : ComputableInPolyTime supportWord W NS := by
  let slots := (zipIdx B).comp bitsToList
  let yes := filterWithInput (test := fun (_ : Bits) (p : Bool × Nat) => p.1)
    slots (snd W P).fst'
  exact (map (unary_to_binary.comp (snd B U))).comp yes

private theorem supportBlock_poly : ComputableInPolyTime supportBlock S NS :=
  flatMapWithInput (f := fun (_ : Options) w => supportWord w) id'
    (supportWord_poly.comp (snd S W))

private theorem support_poly : ComputableInPolyTime support BS NS :=
  flatMapWithInput (f := fun (_ : Blocks) b => supportBlock b) id'
    (supportBlock_poly.comp (snd BS S))

private theorem tag_poly : ComputableInPolyTime tag (encPair S U) Cell := by
  let resources := ((map (sumInl N encVertex)).comp supportBlock_poly).comp (fst S U)
  exact ((snd S U).prod (const (encOut := encOption U) none)).prod (cons' resources (const []))

private theorem groups_poly : ComputableInPolyTime groups BS FS :=
  Cover.components_poly.comp ((map tag_poly).comp (zipIdx S))

private theorem readBlock_poly : ComputableInPolyTime (fun p : Blocks × Cover.Cell => readBlock p.1 p.2)
    (encPair BS Cell) S := by
  exact listGetDWithInput (fst BS Cell) (snd BS Cell).fst'.fst' []

private theorem readGroup_poly : ComputableInPolyTime (fun p : Blocks × Cover.Family => readGroup p.1 p.2)
    (encPair BS F) BS := by
  let q := encPair BS F
  exact mapWithInput (f := fun (p : Blocks × Cover.Family) c => readBlock p.1 c) (snd BS F)
    (readBlock_poly.comp ((fst q Cell).fst'.prod (snd q Cell)))

theorem layout_poly : ComputableInPolyTime layout BS (encList BS) := by
  exact mapWithInput (f := fun bs g => readGroup bs g) groups_poly
    (readGroup_poly.comp (id' (encIn := encPair BS F)))

private theorem mask_poly : ComputableInPolyTime (fun p : Bits × List Nat => mask p.1 p.2)
    (encPair W NS) W := by
  let q := encPair W NS
  let positions := (zipIdx B).comp (bitsToList.comp (fst W NS))
  let lookup := contains (fst q P).snd' (unary_to_binary.comp (snd q P).snd')
  have raw := mapWithInput (f := fun (p : Bits × List Nat) (slot : Bool × Nat) =>
    slot.1 && p.2.contains slot.2) positions (bool_and' (snd q P).fst' lookup)
  exact listToBits.comp raw

private theorem within_poly : ComputableInPolyTime within I B := by
  let raw := mask_poly.comp ((fst W BS).prod (support_poly.comp (snd W BS)))
  exact beq raw (fst W BS)

private theorem part_poly : ComputableInPolyTime (fun p : Bits × Blocks => part p.1 p.2) I I :=
  (mask_poly.comp ((fst W BS).prod (support_poly.comp (snd W BS)))).prod (snd W BS)

private theorem localResults_poly : ComputableInPolyTime localResults I (encList O) := by
  let groups := layout_poly.comp (snd W BS)
  have child : ComputableInPolyTime (fun p : Instance × Blocks => part p.1.1 p.2)
      (encPair I BS) I := part_poly.comp ((fst I BS).fst'.prod (snd I BS))
  have answer : ComputableInPolyTime (fun p : Instance × Blocks => adaptive (part p.1.1 p.2))
      (encPair I BS) O := adaptive_poly.comp child
  exact mapWithInput (f := fun (q : Instance) (bs : Blocks) => adaptive (part q.1 bs))
    groups answer

private theorem combine_poly : ComputableInPolyTime combine (encList O) O := by
  let no := contains (id' (encIn := encList O)) (const (encOut := O) (some false))
  let pending := contains (id' (encIn := encList O)) (const (encOut := O) none)
  exact no.ite (const (some false)) (pending.ite (const none) (const (some true)))

attribute [local irreducible] within combine localResults in
theorem attempt_poly : ComputableInPolyTime attempt I O :=
  within_poly.ite (combine_poly.comp localResults_poly) (const (some false))

def solve (q : Instance) : Option Bool :=
  (attempt q).orElse (fun _ => RePair.automatic q)

theorem solve_sound {q : Instance} {v : Bool} (found : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases h : attempt q with
  | none => exact RePair.automatic_exact (by simpa [solve,h] using found)
  | some b => exact attempt_sound (by simpa [solve,h] using found)

theorem solve_retains {q : Instance} {v : Bool} (prior : RePair.automatic q = some v) :
    solve q = some v := by
  cases got : attempt q with
  | none => simp [solve,got,prior]
  | some b =>
    have same : b = v := Bool.eq_iff_iff.mpr
      ((attempt_sound got).trans ((RePair.automatic_exact prior).symm))
    simp [solve,got,same]

attribute [local irreducible] attempt in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let prog := optionElimWithInput (body := fun (_ : Instance) (v : Bool) => some v)
    attempt_poly RePair.automatic_poly ((optionSome B).comp (snd I B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases attempt q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Split

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

private abbrev B := encBool
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := CoordinateComponents.solve (Closure.closed ms)

theorem attempt_sound {ms : Menus} (nd : (allEdges ms).Nodup) {b : Bool}
    (got : attempt ms = some b) : b = true ↔ ∃ bits p, Fits (select ms bits) p :=
  (CoordinateComponents.solve_sound got).trans (Closure.closed_exact nd)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  CoordinateComponents.solve_poly.comp Closure.closed_poly

theorem attempt_retains {ms : Menus} {v : Bool} (prior : Closure.attempt ms = some v) :
    attempt ms = some v := CoordinateComponents.solve_retains prior

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (attempt_sound nd out).trans ((exists_congr fun bits => (learn_none nd bits).symm).trans
    (learnThreeSAT_exact f))

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Split

