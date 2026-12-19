import ResidualPhaseChoiceHellyProduct
import ResidualPhaseChoiceHellyEdgeNeighborhoodNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Domain State)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev W := encPair V E
private abbrev Z := encPair L (encPair L L)
private abbrev Vs := encList V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev X := encPair Q (encPair T Vs)
private abbrev Y := encPair X (encPair W Z)
private abbrev O := encOption B
private abbrev Cs := encList Vs
private abbrev Board := encPair X Cs
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Job := Data × Triple × Witnesses

set_option maxHeartbeats 4600000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

theorem class_of_poly : ComputableInPolyTime (fun p : Data × Choice => classOf p.1 p.2) (encPair X V) V := by
  let fields := fst (encPair X V) V
  let data := fields.fst'
  let a := fields.snd'
  let b := snd (encPair X V) V
  have linked := coherent_choices_poly.comp (data.snd'.fst'.prod (a.prod b))
  have first := findWithInput (test := fun (p : Data × Choice) b => p.2 == b || !coherent p.1.2.1 p.2 b)
    (fst X V).snd'.snd' (bool_or' (beq a b) (bool_not.comp linked))
  exact optionGetDWithInput first (snd X V)

theorem tagged_poly : ComputableInPolyTime tagged X T := by
  have unique := (AutarkyProfile.dedup_poly V).comp (snd Q (encPair T Vs)).snd'
  exact mapWithInput (f := fun (d : Data) a => (classOf d a,a)) unique (class_of_poly.prod (snd X V))

private theorem keys_poly : ComputableInPolyTime keys T Vs := (AutarkyProfile.dedup_poly V).comp (map (fst V V))

private theorem block_poly : ComputableInPolyTime (fun p : Tagged × Choice => block p.1 p.2)
    (encPair T V) Vs := by
  let source := fst (encPair T V) E
  let scored := snd (encPair T V) E
  have members := filterWithInput (test := fun (p : Tagged × Choice) t => t.1 == p.2) (fst T V)
    (beq scored.fst' source.snd')
  exact (map (snd V V)).comp members

theorem cells_poly : ComputableInPolyTime cells T Cs :=
  mapWithInput (f := fun (ts : Tagged) k => block ts k) keys_poly block_poly

theorem shape_poly : ComputableInPolyTime (fun p : Data × Tagged => shape p.1 p.2) (encPair X T) B := by
  let I := encPair X T
  let J := encPair I E
  let v := fst J E
  let a := v.snd'
  let b := snd J E
  let d := v.fst'.fst'
  have link := coherent_choices_poly.comp (d.snd'.fst'.prod (a.snd'.prod b.snd'))
  have expected := bool_or' (beq a.snd' b.snd') (bne a.fst' b.fst')
  have test : ComputableInPolyTime (fun p : ((Data × Tagged) × (Choice × Choice)) × (Choice × Choice) =>
      coherent p.1.1.1.2.1 p.1.2.2 p.2.2 == (p.1.2.2 == p.2.2 || p.1.2.1 != p.2.1))
      (encPair J E) B := beq link expected
  have every := allWithInput (test := fun (p : (Data × Tagged) × (Choice × Choice)) b =>
    coherent p.1.1.2.1 p.2.2 b.2 == (p.2.2 == b.2 || p.2.1 != b.1)) (fst I E).snd' test
  exact allWithInput (test := fun (p : Data × Tagged) a => p.2.all fun b =>
    coherent p.1.2.1 a.2 b.2 == (a.2 == b.2 || a.1 != b.1)) (snd X T) every

theorem product_poly : ComputableInPolyTime (List.prod : List Nat → Nat) Ns N := by
  let fields := fst (encPair Ns N) N
  let multiply := binary_mul.comp (fields.snd'.prod (snd (encPair Ns N) N))
  have checked := foldlWith_of_bounded_growth (encA := N) (encL := Ns) (encB := N)
    (par := fun xs : List Nat => xs) (list := fun xs => xs)
    (step := fun (_ : List Nat) acc a => acc * a) id' id' (const 1) multiply
    (growth := fun xs => (Ns xs).length) PolyBounded.self (fun xs acc a ha => by
      have bound := length_le_encList_of_mem N ha
      have mult := Nat.size_mul_le acc a
      simp only [Ns,N,encNat_apply,Nat.size_eq_bits_len] at bound ⊢
      omega)
  simpa only [← List.prod_eq_foldl_nat] using checked

theorem volume_poly : ComputableInPolyTime volume Cs N :=
  product_poly.comp (map (length_list_binary V))

private theorem sections_poly : ComputableInPolyTime (fun p : Data × Cells × Lit => sections p.1 p.2.1 p.2.2)
    (encPair X (encPair Cs L)) Cs := by
  let I := encPair X (encPair Cs L)
  let part := encPair I Vs
  let input := fst part V
  let d := input.fst'.fst'.fst'
  let w := input.fst'.snd'.snd'
  let a := snd part V
  have test := Anchored.supports_poly.comp (d.prod (w.prod a))
  have restricted := filterWithInput (test := fun (p : (Data × Cells × Lit) × List Choice) a => supports p.1.1.1 p.1.2.2 a)
    (snd I Vs) test
  exact mapWithInput (f := fun (p : Data × Cells × Lit) c => c.filter (supports p.1.1 p.2.2))
    (snd X (encPair Cs L)).fst' restricted

theorem separated_poly : ComputableInPolyTime (fun p : (Data × Cells) × Lit × Lit => separated p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair Board (encPair L L)) B := by
  let I := encPair Board (encPair L L)
  let J := encPair I Vs
  let fields := fst J V
  let d := fields.fst'.fst'.fst'.fst'
  let w := fields.fst'.snd'
  let a := snd J V
  have left := Anchored.supports_poly.comp (d.prod (w.fst'.prod a))
  have right := Anchored.supports_poly.comp (d.prod (w.snd'.prod a))
  have any := anyWithInput (test := fun (p : ((Data × Cells) × Lit × Lit) × List Choice) a =>
      supports p.1.1.1.1 p.1.2.1 a && supports p.1.1.1.1 p.1.2.2 a)
    (snd I Vs) (bool_and' left right)
  have free : ComputableInPolyTime (fun p : ((Data × Cells) × Lit × Lit) × List Choice =>
      !(p.2.any fun a => supports p.1.1.1.1 p.1.2.1 a && supports p.1.1.1.1 p.1.2.2 a))
      J B := bool_not.comp any
  exact anyWithInput (test := fun (p : (Data × Cells) × Lit × Lit) c =>
      !(c.any fun a => supports p.1.1.1 p.2.1 a && supports p.1.1.1 p.2.2 a))
    (fst Board (encPair L L)).snd' free

theorem disjoint_poly : ComputableInPolyTime (fun p : Data × Cells => disjoint p.1 p.2) Board B := by
  let I := encPair Board R
  let J := encPair I L
  let fields := fst J L
  let a := fields.snd'
  let b := snd J L
  have sep := separated_poly.comp (fields.fst'.fst'.prod (a.prod b))
  have inner := allWithInput (test := fun (p : ((Data × Cells) × List Lit) × Lit) y =>
    p.2 == y || separated p.1.1.1 p.1.1.2 p.2 y) (fst I L).snd' (bool_or' (beq a b) sep)
  have every := allWithInput (test := fun (p : (Data × Cells) × List Lit) x => p.2.all fun y =>
    x == y || separated p.1.1 p.1.2 x y) (snd Board R) inner
  let values := (fst X Cs).fst'.snd'.fst'
  exact every.comp (id'.prod ((AutarkyProfile.dedup_poly L).comp values))

theorem covered_volume_poly : ComputableInPolyTime (fun p : Data × Cells => coveredVolume p.1 p.2) Board N := by
  let values := (fst X Cs).fst'.snd'.fst'
  let previous := fst Board L
  let w := snd Board L
  have restricted := sections_poly.comp (previous.fst'.prod (previous.snd'.prod w))
  have volumes := mapWithInput (f := fun (p : Data × Cells) w => volume (sections p.1 p.2 w))
    ((AutarkyProfile.dedup_poly L).comp values) (volume_poly.comp restricted)
  exact binary_sum.comp volumes

theorem inspect_poly : ComputableInPolyTime inspect X O := by
  let d := fst X (encPair T Cs)
  let fields := snd X (encPair T Cs)
  let board := d.prod fields.snd'
  have goodShape := shape_poly.comp (d.prod fields.fst')
  have separate := disjoint_poly.comp board
  have answer := beq (covered_volume_poly.comp board) (volume_poly.comp fields.snd')
  have finish := (bool_and' goodShape separate).ite ((optionSome B).comp answer) (const (encOut := O) none)
  have packed := (id' (encIn := X)).prod (((id' (encIn := T)).prod cells_poly).comp tagged_poly)
  exact finish.comp packed

theorem inspect_wide_poly : ComputableInPolyTime inspectWide X O := by
  have combined := optionElimWithInput (body := fun (_ : Data) b => some b)
    inspect_poly EdgeNeighborhood.inspect_wide_poly ((optionSome B).comp (snd X B))
  exact combined.of_enc_eq (fun d => by cases h : inspect d <;> simp [inspectWide,h])

theorem resolves_poly : ComputableInPolyTime (fun p : Job => resolves p.1 p.2.1 p.2.2) Y B := by
  let len := (length_list L).comp (fst Q (encPair T Vs)).snd'.fst'
  have large := beq inspect_wide_poly (const (encOut := O) (some true))
  have choose := (unary_le' len (const 3)).ite ShortTail.short_poly large
  apply (choose.comp (MaximalSupports.compress_poly.comp ShortTail.narrow_poly)).of_enc_eq
  intro p
  by_cases h : (MaximalSupports.compress (narrow p.1 p.2.1 p.2.2)).1.2.1.length ≤ 3 <;> simp [resolves,h]

theorem refined_poly : ComputableInPolyTime (fun p : State × Domain => refined p.1 p.2) P B :=
  refined_with_poly resolves_poly

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P B :=
  bool_or' (bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3))
    (bool_not.comp Local.badLocal_poly)) refined_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  have found : ComputableInPolyTime pick S (encOption D) := findWithInput (fst G T) eligible_poly
  have work := optionElimWithInput (body := project) found id' ChoiceHelly.project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simp [advance,empty]
  cases h : pick s with
  | none => simp [advance,empty,h]
  | some r => simpa [advance,empty,h] using project_bits s r

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem finish_poly : ComputableInPolyTime finish S (encOption B) := ChoicePair.decideResidual_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage
