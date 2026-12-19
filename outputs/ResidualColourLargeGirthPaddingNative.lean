import ResidualColourLargeGirthPaddingFaces
import ResidualColourOrientationFeedbackNative

namespace CanonicalResidual.ColourApexFold.LargeGirthPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev InputGraph := SquareParityPadding.InputGraph
abbrev encTarget := SquareParityPadding.encTarget

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encTarget
private abbrev J := encPair H U
private abbrev K := encPair E N

set_option maxHeartbeats 1300000

private theorem original_poly : ComputableInPolyTime (fun p : Graph × Nat => SquareParityPadding.original p.1 p.2)
    J E := listGetDWithInput (fst H U).snd' (snd H U) (0,0)

private theorem offset_poly : ComputableInPolyTime (fun p : Graph × Nat => offset p.1 p.2) J N :=
  binary_add' (ApexLift.bound_poly.comp (fst H U))
    (binary_mul' (const (encOut := N) 21) (unary_to_binary.comp (snd H U)))

private theorem place_poly : ComputableInPolyTime (fun p : (Edge × Nat) × Nat => place p.1.1 p.1.2 p.2)
    (encPair K N) N := by
  let ctx := fst K N
  let j := snd K N
  let zero := beq j (const (encOut := N) 0)
  let last := beq j (const (encOut := N) 22)
  let inner := binary_add' ctx.snd' (binary_sub' j (const (encOut := N) 1))
  exact (zero.ite ctx.fst'.fst' (last.ite ctx.fst'.snd' inner)).of_enc_eq (fun p => by simp [place])

private theorem names_at_poly : ComputableInPolyTime
    (fun p : Nat => (List.range 21).map fun j => p+j) N V := by
  let n := fst N N
  let j := snd N N
  exact mapWithInput (f := fun n j => n+j) (const (encOut := V) (List.range 21)) (binary_add' n j)

private theorem names_poly : ComputableInPolyTime (fun p : Graph × Nat => names p.1 p.2) J V :=
  names_at_poly.comp offset_poly

attribute [local irreducible] place in
private theorem wires_at_poly : ComputableInPolyTime (fun p : Edge × Nat =>
    fragment.2.map fun e => (place p.1 p.2 e.1,place p.1 p.2 e.2)) K Es := by
  let ctx := fst K E
  let e := snd K E
  let left := place_poly.comp (ctx.prod e.fst')
  let right := place_poly.comp (ctx.prod e.snd')
  exact mapWithInput (f := fun (p : Edge × Nat) (e : Edge) => (place p.1 p.2 e.1,place p.1 p.2 e.2))
    (const (encOut := Es) fragment.2) (left.prod right)

attribute [local irreducible] place offset SquareParityPadding.original in
theorem wires_poly : ComputableInPolyTime (fun p : Graph × Nat => wires p.1 p.2) J Es := by
  let context : ComputableInPolyTime
      (fun p : Graph × Nat => (SquareParityPadding.original p.1 p.2,offset p.1 p.2)) J K :=
    original_poly.prod offset_poly
  apply (wires_at_poly.comp context).of_enc_eq
  intro p
  simp only [wires,image,Function.comp_apply]

theorem pad_poly : ComputableInPolyTime pad H H := by
  have indices : ComputableInPolyTime (fun g : Graph => List.range g.2.length) H (encList U) :=
    (unary_range' ((length_list E).comp (snd V Es))).of_enc_eq (fun _ => by simp)
  let vertices := flatMapWithInput (f := names) indices names_poly
  let edges := flatMapWithInput (f := wires) indices wires_poly
  exact (listAppend' (fst V Es) vertices).prod edges

def embed (g : InputGraph) : Graph :=
  PairQuotient.normalize (pad (SquareParityPadding.fromStandard g))

theorem embed_poly : ComputableInPolyTime embed encGraph H :=
  PairQuotient.normalize_poly.comp (pad_poly.comp SquareParityPadding.fromStandard_poly)

theorem embed_exact (g : InputGraph) : Colourable (embed g) 3 ↔ g ∈ ThreeColoring :=
  (PairQuotient.normalize_exact _ 3).trans
    ((pad_exact (SquareParityPadding.fromStandard_scoped g)).trans (SquareParityPadding.fromStandard_exact g))

theorem embed_fixed (g : InputGraph) : OrientationFeedback.run (embed g) = some (embed g) :=
  normalized_fixed (SquareParityPadding.fromStandard_scoped g) (SquareParityPadding.fromStandard_loopless g)

def FixedColourable : Set Graph := {g | OrientationFeedback.run g = some g ∧ Colourable g 3}

theorem reduction : PolyTimeReducible encGraph H ThreeColoring FixedColourable := by
  refine ⟨embed,embed_poly,fun g => ?_⟩
  exact ⟨fun good => ⟨embed_fixed g,(embed_exact g).mpr good⟩,fun good => (embed_exact g).mp good.2⟩

theorem fixed_npHard : NPHard H FixedColourable :=
  ThreeColoring_npHard.trans reduction

theorem threeSAT_to_fixed : PolyTimeReducible encCNF H ThreeSAT FixedColourable :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans reduction

private def toStandard (g : Graph) : InputGraph := ⟨g.1,g.2⟩

private theorem fixed_no_loops {g : Graph} (fixed : OrientationFeedback.run g = some g) :
    DiamondReduction.looped g = false := by
  have after := OrientationFeedback.run_fixed g
  rw [fixed] at after
  change OrientationFeedback.step g = some g at after
  apply Bool.eq_false_iff.mpr
  intro loop
  simp only [OrientationFeedback.step,loop,Bool.true_or,ite_true] at after
  contradiction

private theorem toStandard_exact {g : Graph} (noLoops : DiamondReduction.looped g = false) :
    Colourable g 3 ↔ toStandard g ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨colours,proper⟩
    exact ⟨fun x => (colours x).val,fun x _ => (colours x).isLt,fun x hx y hy link same =>
      proper x hx y hy (adjacent_iff.mpr (Cslib.Complexity.Graph.toSimpleGraph_adj.mp link).2)
        (Fin.ext same)⟩
  · rintro ⟨colours,bounded,proper⟩
    let c (x : Nat) : Fin 3 := ⟨colours x%3,Nat.mod_lt _ (by decide)⟩
    refine ⟨c,fun x hx y hy edge same => ?_⟩
    have differs : x ≠ y := by
      intro eq
      subst y
      exact Bool.false_ne_true (noLoops.symm.trans (List.any_eq_true.mpr ⟨x,hx,edge⟩))
    have equal := congrArg Fin.val same
    change colours x%3 = colours y%3 at equal
    rw [Nat.mod_eq_of_lt (bounded x hx),Nat.mod_eq_of_lt (bounded y hy)] at equal
    exact proper x hx y hy (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨differs,adjacent_iff.mp edge⟩) equal

private def ordinaryDecisionInput (g : Graph) : InputGraph :=
  if OrientationFeedback.run g == some g then toStandard g else SAT.toThreeColoring [[]]

private theorem ordinary_poly : ComputableInPolyTime ordinaryDecisionInput H encGraph := by
  have accepted := beq OrientationFeedback.run_poly ((optionSome H).comp id')
  have standard : ComputableInPolyTime toStandard H encGraph :=
    encGraph_mk_polyTime (fst V Es) (snd V Es)
  exact accepted.ite standard (const (SAT.toThreeColoring [[]]))

theorem fixed_to_threeColouring : PolyTimeReducible H encGraph FixedColourable ThreeColoring := by
  refine ⟨ordinaryDecisionInput,ordinary_poly,fun g => ?_⟩
  change (OrientationFeedback.run g = some g ∧ Colourable g 3) ↔ ordinaryDecisionInput g ∈ ThreeColoring
  by_cases fixed : OrientationFeedback.run g = some g
  · have yes : (OrientationFeedback.run g == some g) = true := beq_iff_eq.mpr fixed
    have reduced : ordinaryDecisionInput g = toStandard g := by
      unfold ordinaryDecisionInput
      exact ite_eq_left yes
    simpa only [reduced,fixed,true_and] using toStandard_exact (fixed_no_loops fixed)
  · have no : (OrientationFeedback.run g == some g) = false :=
      Bool.eq_false_iff.mpr (fun yes => fixed (beq_iff_eq.mp yes))
    have invalid : ¬ ([[]] : CNF Nat) ∈ SAT := by
      rintro ⟨a,holds⟩
      simp at holds
    simp only [fixed,false_and,ordinaryDecisionInput,no,Bool.false_eq_true,ite_false,
      SAT.toThreeColoring_mem_iff,invalid]

theorem fixed_npComplete : NPComplete H FixedColourable :=
  ⟨fixed_to_threeColouring.mem_NP ThreeColoring_npComplete.1,fixed_npHard⟩

theorem P_eq_NP_of_fixed_solver (solve : Graph → Bool)
    (fast : ComputableInPolyTime solve H encBool)
    (correct : ∀ g,OrientationFeedback.run g = some g → (solve g = true ↔ Colourable g 3))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ embed,fast.comp embed_poly,fun g =>
    ((correct (embed g) (embed_fixed g)).trans (embed_exact g)).symm⟩

end CanonicalResidual.ColourApexFold.LargeGirthPadding
