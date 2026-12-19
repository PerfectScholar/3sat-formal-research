import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsNativeStep

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open ConditionedComponents (leaf)

set_option maxRecDepth 22500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev Mark := encSum O B
private abbrev StackValue := List Verdict
private abbrev Stack := encList O

private theorem code_bound_poly : PolyBounded (fun s : Board => (M s).length) codeBound := by
  let vars := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  have labels := vars.polyBounded_length
  have count : PolyBounded (fun s : Board => (M s).length) (fun s => s.2.distinctVars.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list N).comp vars).polyBounded_length
  have names : PolyBounded (fun s : Board => (M s).length) nameBound :=
    count.mul (((PolyBounded.const 2).mul labels).add (.const 1))
  have eqs : PolyBounded (fun s : Board => (M s).length) equationsBound :=
    count.mul (((PolyBounded.const 4).mul names).add (.const 5))
  have table := (chart_poly.comp (snd G C)).polyBounded_length
  have payload : PolyBounded (fun s : Board => (M s).length) boardBound :=
    PolyBounded.self.add ((((PolyBounded.const 2).mul (table.add eqs)).add (.const 1)).add (snd G C).polyBounded_length)
  have countW : PolyBounded (fun s : Board => (M s).length) weight := by
    simpa only [encUnary_apply,List.length_replicate] using weight_poly.polyBounded_length
  exact countW.mul (((PolyBounded.const 2).mul (payload.add (.const 4))).add (.const 1))

theorem program_poly (k : Nat) : ComputableInPolyTime (program k) M Code := by
  let rounds := unary_add' ((length_list R).comp (snd G C)) (const 1)
  let start := cons' ask_poly (const [])
  exact ComputableInPolyTime.iterate rounds start (expand_poly k) code_bound_poly
    (fun s n _ => waves_bits k n s)

private theorem combine_poly : ComputableInPolyTime (fun p : Verdict × Verdict => ConditionedComponents.combine p.1 p.2)
    (encPair O O) O :=
  (bool_or' (optionGetDWithInput (fst O O) (const false)) (optionGetDWithInput (snd O O) (const false))).ite
    (const (some true)) ((bool_and' (optionIsSome (fst O O)) (optionIsSome (snd O O))).ite
      (const (some false)) (const none))

private theorem invert_poly : ComputableInPolyTime invert O O :=
  optionMapWithInput (f := fun (_ : Verdict) b => !b) id' (bool_not.comp (snd O B))

private theorem meet_poly : ComputableInPolyTime (fun p : Verdict × Verdict => meet p.1 p.2) (encPair O O) O :=
  invert_poly.comp (combine_poly.comp ((invert_poly.comp (fst O O)).prod (invert_poly.comp (snd O O))))

private theorem tick_stack_poly :
    ComputableInPolyTime (fun p : StackValue × Token => tickStack p.1 p.2) (encPair Stack Tok) Stack := by
  let code (p : StackValue × Bool) := tickStack p.1 (.inr (.inr p.2))
  have operate : ComputableInPolyTime code (encPair Stack B) Stack := by
    let s := fst Stack B
    let tl := (listTail O).comp s
    let hd := listHeadDWithInput s (const none)
    let left := listHeadDWithInput tl (const none)
    let pair := left.prod hd
    let val := (snd Stack B).ite (combine_poly.comp pair) (meet_poly.comp pair)
    exact cons' val ((listTail O).comp tl)
  have mark : ComputableInPolyTime (fun p : StackValue × (Verdict ⊕ Bool) => tickStack p.1 (.inr p.2))
      (encPair Stack Mark) Stack := by
    let Q := encPair Stack Mark
    have machine := sumElimWithInput
      (left := fun (p : StackValue × (Verdict ⊕ Bool)) v => v :: p.1)
      (right := fun (p : StackValue × (Verdict ⊕ Bool)) b => code (p.1,b))
      (snd Stack Mark)
      (cons' (snd Q O) (fst Q O).fst') (operate.comp ((fst Q B).fst'.prod (snd Q B)))
    exact machine.of_enc_eq (fun p => by cases p.2 <;> rfl)
  let Q := encPair Stack Tok
  have machine := sumElimWithInput
    (left := fun (p : StackValue × Token) (_ : Board) => none :: p.1)
    (right := fun (p : StackValue × Token) t => tickStack p.1 (.inr t))
    (snd Stack Tok)
    (cons' (const none) (fst Q M).fst') (mark.comp ((fst Q Mark).fst'.prod (snd Q Mark)))
  exact machine.of_enc_eq (fun p => by cases p.2 <;> rfl)

private theorem stack_bits_growth (s : StackValue) (t : Token) : (Stack (tickStack s t)).length ≤ (Stack s).length+7 := by
  have push (v : Verdict) (xs : StackValue) : (Stack (v::xs)).length ≤ (Stack xs).length+7 := by
    have cell : (O v).length ≤ 3 := by
      rcases v with _ | (_ | _) <;> decide
    change ((encList O) (v::xs)).length ≤ ((encList O) xs).length+7
    rw [encList_cons,List.length_append,length_frame]
    omega
  rcases t with b | (a | useOr)
  · exact push none s
  · exact push a s
  · have tails : (Stack s.tail.tail).length ≤ (Stack s).length :=
      length_encList_sublist O ((List.tail_sublist _).trans (List.tail_sublist _))
    have cap := push (if useOr then ConditionedComponents.combine (s.tail.headD none) (s.headD none)
      else meet (s.tail.headD none) (s.headD none)) s.tail.tail
    exact cap.trans (Nat.add_le_add_right tails _)

theorem eval_poly : ComputableInPolyTime (fun xs : List Token => (xs.foldl tickStack []).headD none) Code O := by
  have go : ComputableInPolyTime (fun xs : List Token => xs.foldl tickStack []) Code Stack := by
    refine foldlWithInput_of_bounded_growth (encA := Tok) (encL := Code) (encB := Stack)
      (list := id) (step := fun (_ : List Token) stk t => tickStack stk t) (const [])
      ⟨id',tick_stack_poly.comp ((fst (encPair Code Stack) Tok).snd'.prod (snd (encPair Code Stack) Tok)),
       inferInstance,inferInstance⟩ (growth := fun _ => 7) ⟨PolyBounded.const 7,?_⟩
    intro src stk t _
    exact stack_bits_growth stk t
  exact listHeadDWithInput go (const none)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) M O := eval_poly.comp (program_poly k)

#print axioms program_poly
#print axioms run_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
