import ResidualWideRelativePaletteBarrier
import ResidualWideRelativePaletteRecovery
import ResidualWideRelativeHellyEliminationNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (build encOracle)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev V := encPair N D
private abbrev Vs := encList V
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev PairEnc := encPair E E
private abbrev Ps := encList PairEnc
private abbrev C := encCNF

abbrev encBoard : Board ↪ List Bool := encPair Vs Ps

set_option maxHeartbeats 1600000

theorem copies_poly : ComputableInPolyTime copies R D := by
  let row (n : Nat) := cons' (const (encOut := L) (n,true)) (id' (encIn := R))
  exact cons' (row 0) (cons' (row 1) (cons' (row 2) (cons' (row 3) (const []))))

theorem shade_poly : ComputableInPolyTime shade V V := by
  let packed := flatMapWithInput (f := fun (_ : CompatibilityClosure.Domain) r => copies r) id'
    (copies_poly.comp (snd D R))
  exact (binary_add' (fst N D) (const 3)).prod (packed.comp (snd N D))

theorem shaded_poly : ComputableInPolyTime shaded encBoard Vs :=
  listAppend' (const ((List.finRange 3).map auxiliary)) ((map shade_poly).comp (fst Vs Ps))

theorem tone_poly : ComputableInPolyTime tone R N := (headD (encA := L) (0,false)).fst'

theorem drop_poly : ComputableInPolyTime drop E E :=
  (binary_sub' (fst N R) (const 3)).prod ((listTail L).comp (snd N R))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compatible_poly :
    ComputableInPolyTime (fun q : Board × Pair => compatible q.1 q.2.1 q.2.2) (encPair encBoard PairEnc) B := by
  let left := (snd encBoard PairEnc).fst'
  let right := (snd encBoard PairEnc).snd'
  let near := bool_or' (binary_lt' left.fst' (const 3)) (binary_lt' right.fst' (const 3))
  let color := beq (tone_poly.comp left.snd') (tone_poly.comp right.snd')
  let names := beq left.fst' right.fst'
  let restored := allowed_poly.comp ((fst encBoard PairEnc).prod ((drop_poly.comp left).prod (drop_poly.comp right)))
  exact near.ite (beq names color) (bool_and' color restored)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem catalog_poly : ComputableInPolyTime (fun q : Board × List Endpoint => catalog q.1 q.2)
    (encPair encBoard Es) Ps := by
  let X := encPair encBoard Es
  let Y := encPair X E
  let input := fst Y E
  let test := compatible_poly.comp (input.fst'.fst'.prod (input.snd'.prod (snd Y E)))
  let keep := filterWithInput (test := fun (q : (Board × List Endpoint) × Endpoint) e =>
    compatible q.1.1 q.2 e) (fst X E).snd' test
  let block := mapWithInput (f := fun (q : (Board × List Endpoint) × Endpoint) e => (q.2,e))
    keep (input.snd'.prod (snd Y E))
  exact flatMapWithInput (f := fun (q : Board × List Endpoint) x =>
    (q.2.filter (compatible q.1 x)).map (x,·)) (snd encBoard Es) block

theorem pad_poly : ComputableInPolyTime pad encBoard encBoard :=
  shaded_poly.prod (catalog_poly.comp (id'.prod (endpoints_poly.comp shaded_poly)))

theorem normalize_poly : ComputableInPolyTime normalize C C := by
  have empty : ComputableInPolyTime (List.isEmpty : Clause Nat → Bool) R B := by fun_prop
  let anyEmpty := anyWithInput (test := fun (_ : CNF Nat) r => r.isEmpty) id'
    (empty.comp (snd C R))
  exact anyEmpty.ite (const (encOut := C) [[(0,false)],[(0,true)]])
    (cons' (const (encOut := R) [(0,false),(0,true)]) id')

theorem base_poly : ComputableInPolyTime base C encBoard := by
  have unit : ComputableInPolyTime (fun l : Literal Nat => [l]) L R :=
    cons' id' (const [])
  have choices : ComputableInPolyTime rowChoices R D := map unit
  have ds := (map choices).comp normalize_poly
  exact prepare_poly.comp ((const (encOut := encOracle) (build [])).prod ds)

theorem image_poly : ComputableInPolyTime image C encBoard := pad_poly.comp base_poly

private abbrev Answer := encOption B
private abbrev OptionBoard := encOption encBoard

private theorem retain_poly : ComputableInPolyTime retain E B :=
  bool_and' (binary_le' (const 3) (fst N R))
    (beq (tone_poly.comp (snd N R)) (const 3))

private theorem unshade_poly : ComputableInPolyTime unshade V V := by
  let key := binary_sub' (fst N D) (const 3)
  let row := beq (tone_poly.comp (snd D R)) (const 3)
  let chosen := filterWithInput (test := fun (_ : CompatibilityClosure.Domain) r => representative r)
    id' row
  exact key.prod (((map (listTail L)).comp chosen).comp (snd N D))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem unpad_poly : ComputableInPolyTime unpad encBoard encBoard := by
  let vs := fst Vs Ps
  let ps := snd Vs Ps
  let named := binary_le' (const 3) (snd encBoard V).fst'
  let keepV := filterWithInput (test := fun (_ : Board) (v : Vertex) => originalKey v.1) vs named
  let edge := snd encBoard PairEnc
  let keepP := filterWithInput (test := fun (_ : Board) (pq : Pair) => retain pq.1 && retain pq.2) ps
    (bool_and' (retain_poly.comp edge.fst') (retain_poly.comp edge.snd'))
  let strippedPair := (drop_poly.comp (fst E E)).prod (drop_poly.comp (snd E E))
  exact ((map unshade_poly).comp keepV).prod ((map strippedPair).comp keepP)

attribute [local irreducible] ComputableInPolyTime encPair encList pad unpad in
theorem recover_poly : ComputableInPolyTime recover encBoard OptionBoard := by
  let input := encPair encBoard encBoard
  let candidate := snd encBoard encBoard
  have detect : ComputableInPolyTime (fun q : Board × Board => pad q.2 == q.1) input B :=
    beq (pad_poly.comp candidate) (fst encBoard encBoard)
  let reify := (optionSome encBoard).comp candidate
  have check : ComputableInPolyTime (fun q : Board × Board => if pad q.2 == q.1 then some q.2 else none)
      input OptionBoard := detect.ite reify (const (encOut := OptionBoard) none)
  change ComputableInPolyTime (fun s => if pad (unpad s) == s then some (unpad s) else none)
    encBoard OptionBoard
  exact check.comp ((id' (encIn := encBoard)).prod unpad_poly)

theorem from_board_poly : ComputableInPolyTime fromBoard encBoard Answer := by
  let second := optionElimWithInput (body := fun (_ : Board) out => Helly.fromBoard out)
    recover_poly (const (encOut := Answer) none) (Helly.from_board_poly.comp (snd encBoard encBoard))
  have bind : ComputableInPolyTime (fun s => (recover s).bind Helly.fromBoard) encBoard Answer :=
    second.of_enc_eq (fun s => by cases recover s <;> rfl)
  exact BinaryTorsoPath.Mixed.orElse_poly Helly.from_board_poly bind

def StalledSAT : Set Board := {s | Stalled s ∧ Model s}

theorem stalled_sat_hard : NPHard encBoard StalledSAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨image,image_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (image_stalled f)).trans (image_exact f)).symm

theorem P_eq_NP_of_stalled_decider (ask : Board → Bool)
    (native : ComputableInPolyTime ask encBoard B)
    (correct : ∀ s,Stalled s → (ask s = true ↔ Model s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨ask ∘ image,native.comp image_poly,fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (image_stalled f)).trans (image_exact f)).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette
