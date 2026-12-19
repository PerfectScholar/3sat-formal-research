
import ResidualCyclicWindowRelativeBinaryArmTwoEdgePathsReduction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev I := encPair U U

private theorem size_poly : ComputableInPolyTime size U U :=
  unary_add' (unary_mul' (const 3) id') (const 2)

private theorem paths_poly : ComputableInPolyTime paths F U :=
  unary_mul' (const 3) (length_list R)

private theorem left_poly : ComputableInPolyTime left U N :=
  binary_add' (binary_mul' (const 3) unary_to_binary) (const 2)

private theorem right_poly : ComputableInPolyTime right U N :=
  binary_add' (binary_mul' (const 3) unary_to_binary) (const 3)

private theorem middle_poly : ComputableInPolyTime middle U N :=
  binary_add' (binary_mul' (const 3) unary_to_binary) (const 4)

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2) (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

attribute [local irreducible] pin middle in
theorem quiet_poly : ComputableInPolyTime quiet U G := by
  let pinFalse := pin_poly.comp (id'.prod (const (encOut := B) false))
  let tail := (map (pinFalse.comp middle_poly)).comp range
  unfold quiet
  exact cons' (const (pin 0 false)) (cons' (const (pin 1 false)) tail)

attribute [local irreducible] size left right middle in
private theorem edgeRows_poly : ComputableInPolyTime (fun p : Nat × Nat => edgeRows p.1 p.2) I G := by
  let k := unary_to_binary.comp (size_poly.comp (fst U U))
  let i := snd U U
  let first := k
  let last := binary_add' k (const (encOut := N) 1)
  let atMid := binary_add' k (middle_poly.comp i)
  let a := binary_add' k (left_poly.comp i)
  let b := binary_add' k (right_poly.comp i)
  let row {x y z : Nat × Nat → Nat}
      (xCost : ComputableInPolyTime x I N) (yCost : ComputableInPolyTime y I N)
      (zCost : ComputableInPolyTime z I N) :=
    encAffineEquation_mk_polyTime N (cons' xCost (cons' yCost (cons' zCost (const (encOut := Ns) [])))) (const true)
  unfold edgeRows edge
  simp only [Nat.add_zero]
  exact cons' (row first atMid a) (cons' (row atMid last b) (const (encOut := G) []))

attribute [local irreducible] size edgeRows in
theorem topology_poly : ComputableInPolyTime topology U G := by
  let k := unary_to_binary.comp size_poly
  let endNames := cons' k (cons' (binary_add' k (const (encOut := N) 1)) (const (encOut := Ns) []))
  let ends := encAffineEquation_mk_polyTime N endNames (const true)
  let all := flatMapWithInput (f := edgeRows) range edgeRows_poly
  unfold topology UniformPath.differ
  simp only [Nat.zero_add]
  exact cons' ends all

private theorem pickRow_poly : ComputableInPolyTime pickRow U E := by
  let base := unary_mul' (const (encOut := U) 3) id'
  let cell (j : Nat) := left_poly.comp (unary_add' base (const j))
  unfold pickRow
  exact encAffineEquation_mk_polyTime N (cons' (cell 0) (cons' (cell 1)
    (cons' (cell 2) (const (encOut := Ns) [])))) (const true)

private theorem at_poly (j : Nat) : ComputableInPolyTime (fun r : Clause Nat => r[j]?) R (encOption L) := by
  let stored := map (optionSome L)
  let get := listGetDWithInput stored (const (encOut := U) j) none
  exact get.of_enc_eq (fun r => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases r[j]? <;> rfl)

attribute [local irreducible] pin in
private theorem falseLink_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Option (Literal Nat) => falseLink p.1.1 p.1.2 p.2)
    (encPair (encPair N N) (encOption L)) E := by
  let P := encPair N N
  let Q := encPair P (encOption L)
  let ctx := fst P (encOption L)
  let unit := pin_poly.comp (ctx.snd'.prod (const (encOut := B) true))
  let input := fst Q L
  let l := snd Q L
  let k := input.fst'.fst'
  let src := binary_add' (binary_mul' (const (encOut := N) 2) k) l.fst'
  let vs := cons' input.fst'.snd' (cons' src (const (encOut := Ns) []))
  have row : ComputableInPolyTime
      (fun p : ((Nat × Nat) × Option (Literal Nat)) × Literal Nat =>
        (⟨[p.1.1.2,sourceName p.1.1.1 p.2.1],p.2.2⟩ : AffineEquation Nat))
      (encPair Q L) E := encAffineEquation_mk_polyTime N vs l.snd'
  exact (optionElimWithInput (body := fun (p : (Nat × Nat) × Option (Literal Nat)) l =>
      (⟨[p.1.2,sourceName p.1.1 l.1], l.2⟩ : AffineEquation Nat))
    (snd P (encOption L)) unit row).of_enc_eq
      (fun p => by rcases p with ⟨⟨k,v⟩,l⟩; cases l <;> rfl)

attribute [local irreducible] pickRow right falseLink in
private theorem outsideBlock_poly : ComputableInPolyTime
    (fun p : Nat × (Clause Nat × Nat) => outsideBlock p.1 p.2.1 p.2.2)
    (encPair N (encPair R U)) G := by
  let k := fst N (encPair R U)
  let r := (snd N (encPair R U)).fst'
  let i := (snd N (encPair R U)).snd'
  let base := unary_mul' (const (encOut := U) 3) i
  let target (j : Nat) := right_poly.comp (unary_add' base (const j))
  let link (j : Nat) := falseLink_poly.comp ((k.prod (target j)).prod ((at_poly j).comp r))
  unfold outsideBlock
  exact cons' (pickRow_poly.comp i) (cons' (link 0) (cons' (link 1) (cons' (link 2) (const (encOut := G) []))))

attribute [local irreducible] size paths outsideBlock in
theorem outside_poly : ComputableInPolyTime outside F G := by
  let ctx := encPair F N
  let entry := encPair R U
  let indices := (zipIdx R).comp (fst F N)
  let k := (fst ctx entry).snd'
  let r := snd ctx entry
  let make := outsideBlock_poly.comp (k.prod r)
  let all := flatMapWithInput (f := fun (p : CNF Nat × Nat) (r,i) => outsideBlock p.2 r i) indices make
  unfold outside
  exact all.comp (id'.prod (unary_to_binary.comp (size_poly.comp paths_poly)))

attribute [local irreducible] paths size quiet topology board outside in
theorem encode_poly : ComputableInPolyTime encode F S := by
  let q := paths_poly
  let fixed := quiet_poly.comp q
  let graph := topology_poly.comp q
  let affine := listAppend' outside_poly (listAppend' fixed graph)
  unfold encode assemble
  exact affine.prod (board_poly.comp (size_poly.comp q))

theorem image_poly : ComputableInPolyTime image F S :=
  encode_poly.comp UniformPath.source_poly

def Supported (s : State) : Prop :=
  ∃ n outer, Exterior n outer ∧ (∀ e ∈ outer, e.vars.length ≤ 3) ∧ s = assemble n outer

theorem image_supported (f : CNF Nat) : Supported (image f) :=
  ⟨paths (ArmImage.source f), outside (ArmImage.source f), outside_exterior _, outside_width _, rfl⟩


def separationForm (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(left i,false), (right i,false)]

theorem separationForm_exact (n : Nat) (a : Nat → Bool) :
    (separationForm n).eval a = true ↔ Separate n a := by
  rw [separationForm, CNF.eval_map_eq_true_iff]
  simp only [Separate, List.mem_range]
  apply forall₂_congr
  intro i _
  cases hl : a (left i) <;> cases hr : a (right i) <;>
    simp [Clause.eval_cons, Literal.eval, hl, hr]

theorem supported_affine_width {s : State} (h : Supported s) :
    ∀ e ∈ s.1, e.vars.length ≤ 3 := by
  obtain ⟨n, outer, _, bound, rfl⟩ := h
  intro e he
  change e ∈ outer ++ (quiet n ++ topology n) at he
  rcases List.mem_append.mp he with out | fixed
  · exact bound e out
  rcases List.mem_append.mp fixed with silent | graph
  · simp only [quiet, List.mem_cons, List.mem_map] at silent
    rcases silent with rfl | rfl | ⟨i, _, rfl⟩ <;> simp [pin]
  · rcases List.mem_cons.mp graph with rfl | other
    · simp [UniformPath.differ]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp other
      rcases List.mem_pair.mp hi with rfl | rfl <;> simp [edge]

def Problem : Set State := {s | Supported s ∧ Satisfiable s}

theorem reduction : PolyTimeReducible F S ThreeSAT Problem := by
  refine ⟨image, image_poly, fun f => ?_⟩
  change f ∈ ThreeSAT ↔ Supported (image f) ∧ Satisfiable (image f)
  exact ⟨fun h => ⟨image_supported f, (image_exact f).mpr h⟩, fun h => (image_exact f).mp h.2⟩

theorem npHard : NPHard S Problem := ThreeSAT_npHard.trans reduction

theorem P_eq_NP_of_supported_decider (decideState : State → Bool)
    (cost : ComputableInPolyTime decideState S B)
    (correct : ∀ s, Supported s → (decideState s = true ↔ Satisfiable s))
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  ThreeSAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨decideState ∘ image, cost.comp image_poly, fun f =>
      ((correct _ (image_supported f)).trans (image_exact f)).symm⟩) enc

#print axioms quiet_poly
#print axioms topology_poly
#print axioms outside_poly
#print axioms image_poly
#print axioms image_supported
#print axioms supported_affine_width
#print axioms separationForm_exact
#print axioms reduction
#print axioms npHard
#print axioms P_eq_NP_of_supported_decider

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths
