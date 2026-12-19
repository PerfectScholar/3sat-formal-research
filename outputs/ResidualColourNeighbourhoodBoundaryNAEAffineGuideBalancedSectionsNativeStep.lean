import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsBounds

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open ConditionedComponents (leaf)

set_option maxRecDepth 22500
set_option maxHeartbeats 250000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev Ms := encList M
private abbrev S := encOption Ms
private abbrev Cs := encPair S S
private abbrev Mark := encSum O B

private theorem lift_poly : ComputableInPolyTime ResidualProduct.lift M M := by
  let raw := snd G C
  exact (listAppend' (chart_poly.comp raw) (fst G C)).prod raw

private theorem refuted_poly : ComputableInPolyTime ConditionedComponents.refuted M B := by
  let nonempty := allWithInput (test := fun (_ : Formula) (r : Row) => !r.isEmpty) (id' (encIn := C))
    (bool_not.comp ((listIsEmpty' L).comp (snd C R)))
  exact bool_not.comp (bool_and' (XORSAT.computableInPolyTime_solve.comp (fst G C)) (nonempty.comp (snd G C)))

private theorem compile_poly : ComputableInPolyTime (fun p : Board × Lit => compile p.1 p.2) (encPair M L) S := by
  let fixed := ConditionedComponents.condition_poly
  let pieces := CoupledComponents.bundle_poly.comp (ReducedComponents.board_poly.comp fixed)
  let nonempty := bool_not.comp ((listIsEmpty' R).comp (snd G C))
  let children := (map lift_poly).comp ((filter nonempty).comp pieces)
  exact (refuted_poly.comp fixed).ite (const none) ((optionSome Ms).comp children)

attribute [local irreducible] compile in
theorem cut_for_poly : ComputableInPolyTime (fun q : Board × Nat => cutFor q.1 q.2) (encPair M N) Cs := by
  have side (b : Bool) : ComputableInPolyTime (fun q : Board × Nat => compile q.1 (q.2,b))
      (encPair M N) S :=
    compile_poly.comp ((fst M N).prod ((snd M N).prod (const (encOut := B) b)))
  exact ((side false).prod (side true)).of_enc_eq (fun _ => rfl)

private theorem boards_poly : ComputableInPolyTime boards S Ms :=
  optionGetDWithInput id' (const [])

private theorem cut_boards_poly : ComputableInPolyTime cutBoards Cs Ms :=
  listAppend' (boards_poly.comp (fst S S)) (boards_poly.comp (snd S S))

theorem weight_poly : ComputableInPolyTime weight M U := by
  let n := (length_list R).comp (snd G C)
  let square := unary_mul' n n
  let atLeast := (unary_le' square (const 1)).ite (const 1) square
  have mul := unary_mul' (const 8) atLeast
  exact mul.of_enc_eq (fun s => by
    apply congrArg U
    change 8 * max 1 (s.2.length*s.2.length) = 8 * (if decide (s.2.length*s.2.length ≤ 1) = true then 1 else s.2.length*s.2.length)
    simp only [decide_eq_true_eq]
    by_cases h : s.2.length*s.2.length ≤ 1
    · rw [max_eq_left h,ite_eq_left h]
    · rw [max_eq_right (by omega),ite_eq_right h])

private theorem value_poly : ComputableInPolyTime value O Tok :=
  (sumInr M Mark).comp (sumInl O B)

theorem ask_poly : ComputableInPolyTime ask M Tok := sumInl M Mark

theorem section_code_poly : ComputableInPolyTime sectionCode S Code := by
  let children := snd S Ms
  let each : ComputableInPolyTime (fun b : Board => [ask b,op false]) M Code :=
    cons' ask_poly (const [op false])
  let tail := (flatten Tok).comp ((map each).comp children)
  have machine := optionElimWithInput (body := fun (_ : Section) bs => value (some true) ::
    bs.flatMap (fun b => [ask b,op false])) id' (const [value (some false)])
      ((cons' (const (value (some true))) tail).of_enc_eq (fun p => by
        apply congrArg Code
        change value (some true) :: p.2.flatMap (fun b => [ask b,op false]) = _
        rw [List.flatMap_def]
        rfl))
  exact machine.of_enc_eq (fun q => by cases q <;> rfl)

theorem cut_code_poly : ComputableInPolyTime cutCode Cs Code :=
  listAppend' (listAppend' (section_code_poly.comp (fst S S)) (section_code_poly.comp (snd S S)))
    (const [op true])

private theorem qualifies_poly : ComputableInPolyTime (fun p : Board × Cut => qualifies p.1 p.2)
    (encPair M Cs) B := by
  let Q := encPair M Cs
  let list := cut_boards_poly.comp (snd M Cs)
  let child := (length_list R).comp (snd Q M).snd'
  let half := unary_le' (unary_mul' (const 2) child)
    ((length_list R).comp (fst Q M).fst'.snd')
  exact allWithInput (test := fun (p : Board × Cut) (b : Board) => decide (2*b.2.length ≤ p.1.2.length))
    list half

theorem choose_poly : ComputableInPolyTime choose M (encOption N) :=
  findWithInput (test := fun (s : Board) v => qualifies s (cutFor s v))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))
    (qualifies_poly.comp ((fst M N).prod cut_for_poly))

private theorem offer_poly (k : Nat) : ComputableInPolyTime (offer k) M Code := by
  let guard := optionElimWithInput (body := fun s v => cutCode (cutFor s v))
    choose_poly (const [value none]) (cut_code_poly.comp cut_for_poly)
  exact (optionElimWithInput (body := fun (_ : Board) b => [value (some b)]) (ConditionedComponents.leaf_poly k)
    guard (cons' (value_poly.comp ((optionSome B).comp (snd M B))) (const []))).of_enc_eq
      (fun s => by cases h : ConditionedComponents.leaf k s <;> cases found : choose s <;> simp [offer,h,found])

theorem expand_poly (k : Nat) : ComputableInPolyTime (expand k) Code Code :=
  ((flatten Tok).comp (map (sumElim (offer_poly k) (cons' (sumInr M Mark) (const []))))).of_enc_eq
    (fun xs => by simp [expand,List.flatMap_def]; rfl)

#print axioms cut_for_poly
#print axioms choose_poly
#print axioms expand_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
