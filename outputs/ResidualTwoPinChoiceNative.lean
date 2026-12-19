import ResidualTwoPinChoiceNetwork
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def slotName (c : Axis) (offset n : Nat) : Nat := 3*(3*n+offset)+c.val

def litName (c : Axis) (l : Literal Nat) : Literal Nat := (slotName c 2 l.1,l.2)

def emit (c : Axis) (p : Clause Nat × Nat) : CNF Nat :=
  [[(c.val,false),(3+c.val,false),(slotName c 3 p.2,true)],
    [(slotName c 3 p.2,false),litName c (read p.1 0),(slotName c 4 p.2,true)],
    [(slotName c 4 p.2,false),litName c (read p.1 1),litName c (read p.1 2)]]

def numberedCopy (c : Axis) (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap (emit c)

def assemble (f : CNF Nat) : CNF Nat :=
  switches.relabel visit ++ (numberedCopy 0 f ++ numberedCopy 1 f ++ numberedCopy 2 f)

private theorem relabel_gadget (c : Axis) (p : Clause Nat × Nat) :
    ((gadget p.1 p.2).relabel (location c)).relabel visit = emit c p := by
  simp [CNF.relabel,Clause.relabel,gadget,wire,emit,location,visit,code,slotName,litName]

theorem assemble_eq (f : CNF Nat) : assemble f = encoded f := by
  have same (c : Axis) :
      ((localRows f).relabel (location c)).relabel visit = numberedCopy c f := by
    unfold localRows numberedCopy CNF.relabel
    rw [List.map_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    exact relabel_gadget c p
  unfold encoded network assemble CNF.relabel
  rw [List.map_append,List.map_flatMap]
  change switches.relabel visit ++ (_ ++ _ ++ _) =
    switches.relabel visit ++ axes.flatMap (fun i => ((localRows f).relabel (location i)).relabel visit)
  simp [axes,same,List.append_assoc]

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev I := encPair R U

private theorem slots_poly (c : Axis) (k : Nat) :
    ComputableInPolyTime (slotName c k) N N := by
  have step : ComputableInPolyTime (fun n : Nat => 3*n+k) N N :=
    binary_add' (binary_mul' (const 3) id') (const k)
  exact binary_add' (binary_mul' (const 3) step) (const c.val)

private theorem literal_poly (c : Axis) : ComputableInPolyTime (litName c) L L :=
  ((slots_poly c 2).comp (fst N B)).prod (snd N B)

private theorem triple_poly {α : Type} {enc : α ↪ List Bool} {l m n : α → Literal Nat}
    (hl : ComputableInPolyTime l enc L)
    (hm : ComputableInPolyTime m enc L)
    (hn : ComputableInPolyTime n enc L) :
    ComputableInPolyTime (fun a => [l a,m a,n a]) enc R :=
  cons' hl (cons' hm (cons' hn (const [])))

private theorem emit_poly (c : Axis) : ComputableInPolyTime (emit c) I C := by
  let row := fst R U
  let index := unary_to_binary.comp (snd R U)
  let top := (slots_poly c 3).comp index
  let bot := (slots_poly c 4).comp index
  let use := fun j => ((literal_poly c).comp (EUThreeSAT.computableInPolyTime_literalAt j)).comp row
  let p := triple_poly (const (c.val,false)) (const (3+c.val,false)) (top.prod (const true))
  let q := triple_poly (top.prod (const false)) (use 0) (bot.prod (const true))
  let r := triple_poly (bot.prod (const false)) (use 1) (use 2)
  exact cons' p (cons' q (cons' r (const [])))

theorem numberedCopy_poly (c : Axis) : ComputableInPolyTime (numberedCopy c) C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => emit c p) (ComputableInPolyTime.zipIdx R)
    ((emit_poly c).comp (snd C I))

theorem assemble_poly : ComputableInPolyTime assemble C C :=
  listAppend' (const (switches.relabel visit))
    (listAppend' (listAppend' (numberedCopy_poly 0) (numberedCopy_poly 1)) (numberedCopy_poly 2))

theorem encoded_poly : ComputableInPolyTime encoded C C :=
  assemble_poly.of_enc_eq (fun f => congrArg (fun xs : CNF Nat => C xs) (assemble_eq f).symm)

def ExactTwoPin : Set (CNF Nat) :=
  { f | f.IsExactThreeDistinct ∧ PairExtends f }

private def noInput : CNF Nat :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].map (fun z => [(0,x),(1,y),(2,z)])

private theorem noInput_shape : noInput.IsExactThreeDistinct := by decide

private theorem noInput_unsat : ¬ noInput.Satisfiable := by
  rintro ⟨a,good⟩
  have denied (x y z : Bool) : [(0,x),(1,y),(2,z)] ∈ noInput := by
    cases x <;> cases y <;> cases z <;> decide
  have one := (CNF.eval_eq_true_iff ..).mp good _ (denied (!a 0) (!a 1) (!a 2))
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [Clause.eval_cons,Literal.eval,h0,h1,h2] at one

private theorem noInput_rejects : ¬ PairExtends noInput := by
  intro free
  obtain ⟨a,good,_,_⟩ := free (fun _ => false) 0 0
  exact noInput_unsat ⟨a,good⟩

def transform (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then encoded f else noInput

theorem transform_poly : ComputableInPolyTime transform C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encoded_poly (const noInput)

theorem transform_shape (f : CNF Nat) : (transform f).IsExactThreeDistinct := by
  unfold transform
  split
  · rename_i yes
    exact encoded_exact_three ((EUThreeSAT.syntaxCheck_iff f).mp yes)
  · exact noInput_shape

theorem transform_exact (f : CNF Nat) : transform f ∈ ExactTwoPin ↔ f ∈ EUThreeSAT := by
  by_cases good : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp good
    rw [transform,ite_eq_left good]
    exact ⟨fun ys => ⟨shape,(encoded_pair_extends shape).mp ys.2⟩,
      fun ys => ⟨encoded_exact_three shape,(encoded_pair_extends shape).mpr ys.2⟩⟩
  · rw [transform,ite_eq_right good]
    constructor
    · intro bad
      exact (noInput_rejects bad.2).elim
    · intro src
      exact (good ((EUThreeSAT.syntaxCheck_iff f).mpr src.1)).elim

theorem exact_two_pin_hard : NPHard C ExactTwoPin := by
  have red : PolyTimeReducible C C EUThreeSAT ExactTwoPin :=
    ⟨transform,transform_poly,fun f => (transform_exact f).symm⟩
  exact EUThreeSAT_npComplete.2.trans red

def transformThree (f : CNF Nat) : CNF Nat :=
  transform (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

theorem transformThree_poly : ComputableInPolyTime transformThree C C :=
  transform_poly.comp
    (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

theorem transformThree_exact (f : CNF Nat) : PairExtends (transformThree f) ↔ f ∈ ThreeSAT := by
  let g := toEUThreeSAT (toPositiveOneInExactThreeSATThree f)
  have shape := transform_shape g
  change PairExtends (transform g) ↔ f ∈ ThreeSAT
  have semantic : PairExtends (transform g) ↔ transform g ∈ ExactTwoPin :=
    ⟨fun h => ⟨shape,h⟩,fun h => h.2⟩
  rw [semantic,transform_exact]
  change toEUThreeSAT (toPositiveOneInExactThreeSATThree f) ∈ EUThreeSAT ↔ f ∈ ThreeSAT
  rw [mem_EUThreeSAT_toEUThreeSAT_iff,mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

theorem transformThree_shape (f : CNF Nat) : (transformThree f).IsExactThreeDistinct :=
  transform_shape _

private theorem transform_sat_iff (f : CNF Nat) : (transform f).Satisfiable ↔ PairExtends (transform f) := by
  unfold transform
  split
  · rename_i yes
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp yes
    exact (encoded_sat shape).trans (encoded_pair_extends shape).symm
  · exact iff_of_false noInput_unsat noInput_rejects

theorem transformThree_sat (f : CNF Nat) : (transformThree f).Satisfiable ↔ f ∈ ThreeSAT :=
  (transform_sat_iff _).trans (transformThree_exact f)

theorem P_eq_NP_of_two_pin_check (check : CNF Nat → Bool)
    (time : ComputableInPolyTime check C B)
    (correct : ∀ f : CNF Nat, f.IsExactThreeDistinct → (check f = true ↔ PairExtends f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨check ∘ transformThree,time.comp transformThree_poly,fun f => ?_⟩
  exact (transformThree_exact f).symm.trans
    (correct _ (transformThree_shape f)).symm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin
