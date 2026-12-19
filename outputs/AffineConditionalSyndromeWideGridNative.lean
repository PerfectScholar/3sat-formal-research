import AffineConditionalSyndromeWideGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

namespace BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encPair N U
private abbrev P := encPair R (encPair U N)
private abbrev I := encPair U U

theorem other_poly : ComputableInPolyTime (fun p : Nat × Nat => other p.1 p.2) S N := by
  let m := unary_to_binary.comp (snd N U)
  exact binary_add' (fst N U) (binary_add' (binary_mul' (const 2) m) (const 1))

private theorem state_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => work p.1.1 p.1.2 p.2)
    (encPair S U) N := by
  let args := fst S U
  let i := snd S U
  exact binary_add' (binary_add' args.fst' (unary_to_binary.comp args.snd')) (unary_to_binary.comp i)

private theorem links_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => links p.1.1 p.1.2 p.2)
    (encPair S U) R := by
  let pos := snd S U
  let current := state_poly
  let following := state_poly.comp ((fst S U).prod (unary_succ.comp pos))
  let label := binary_add' (fst S U).fst' (unary_to_binary.comp pos)
  exact cons' (current.prod (const false))
    (cons' (label.prod (const true)) (cons' (following.prod (const true)) (const [])))

theorem stripe_poly : ComputableInPolyTime (fun p : Nat × Nat => stripe p.1 p.2) S C := by
  let start := state_poly.comp (id'.prod (const 0))
  let finish := state_poly.comp (id'.prod (snd N U))
  let group := mapWithInput (f := fun (p : Nat × Nat) i => links p.1 p.2 i)
    (unary_range' (snd N U)) links_poly
  exact cons' (cons' (start.prod (const true)) (const []))
    (cons' (cons' (finish.prod (const false)) (const [])) group)

private theorem slot_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => (p.1[p.2]?).toList)
    (encPair R U) R := by
  let xs := fst R U
  let i := snd R U
  let has := unary_lt' i ((length_list L).comp xs)
  let lit := listGetDWithInput xs i ((0,false) : Literal Nat)
  apply (has.ite (cons' lit (const [])) (const [])).of_enc_eq
  rintro ⟨r,j⟩
  by_cases used : j < r.length
  · simp [used,List.getD_eq_getElem?_getD]
  · simp [used]

theorem cell_poly :
    ComputableInPolyTime (fun p : (Clause Nat × (Nat × Nat)) × (Nat × Nat) =>
      cell p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) (encPair P I) R := by
  let args := fst P I
  let pos := snd P I
  let m := args.snd'.fst'
  let base := args.snd'.snd'
  let left := binary_add' base (unary_to_binary.comp pos.fst')
  let rightBase := other_poly.comp (base.prod m)
  let right := binary_add' rightBase (unary_to_binary.comp pos.snd')
  let index := unary_add' (unary_mul' pos.fst' m) pos.snd'
  let external := slot_poly.comp (args.fst'.prod index)
  exact cons' (left.prod (const false)) (cons' (right.prod (const false)) external)

theorem grid_poly :
    ComputableInPolyTime (fun p : Clause Nat × (Nat × Nat) => grid p.1 p.2.1 p.2.2) P C := by
  let H := encPair P U
  let input := fst H U
  let bounds := (fst P U).snd'.fst'
  let per := cell_poly.comp (input.fst'.prod (input.snd'.prod (snd H U)))
  have row := mapWithInput (f := fun (p : (Clause Nat × (Nat × Nat)) × Nat) j =>
    cell p.1.1 p.1.2.1 p.1.2.2 p.2 j) (unary_range' bounds) per
  exact flatMapWithInput (f := fun (p : Clause Nat × (Nat × Nat)) i =>
    (List.range p.2.1).map (cell p.1 p.2.1 p.2.2 i)) (unary_range' (snd R (encPair U N)).fst') row

attribute [local irreducible] stripe grid

theorem encode_poly :
    ComputableInPolyTime (fun p : Clause Nat × (Nat × Nat) => encode p.1 p.2.1 p.2.2) P C := by
  unfold encode
  let dims := snd R (encPair U N)
  have left : ComputableInPolyTime (fun p : Clause Nat × (Nat × Nat) => (p.2.2,p.2.1)) P S :=
    dims.snd'.prod dims.fst'
  have right : ComputableInPolyTime (fun p : Clause Nat × (Nat × Nat) =>
      (other p.2.2 p.2.1,p.2.1)) P S :=
    (other_poly.comp left).prod dims.fst'
  exact listAppend' (listAppend' (stripe_poly.comp left) (stripe_poly.comp right)) grid_poly

theorem scale_poly : ComputableInPolyTime scale R U :=
  unary_succ.comp (unary_sqrt.comp (length_list L))

theorem opening_poly : ComputableInPolyTime opening R N := by
  let A := encList N
  have names : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) R A := map (fst N B)
  let H := encPair (encPair R N) N
  have step : ComputableInPolyTime (fun p : (Clause Nat × Nat) × Nat => max p.1.2 p.2) H N :=
    binary_max' (fst (encPair R N) N).snd' (snd (encPair R N) N)
  have acc : ComputableInPolyTime (fun r : Clause Nat => (r.map Prod.fst).foldl max 0) R N := by
    apply foldlWithInput_of_bounded_growth (step := fun (_ : Clause Nat) => max)
      (const 0) ⟨names,step,inferInstance,inferInstance⟩ (growth := fun r => (A (r.map Prod.fst)).length)
    refine ⟨names.polyBounded_length,?_⟩
    intro r older value used
    cases le_total older value with
    | inl h =>
      rw [max_eq_right h]
      exact (length_le_encList_of_mem N used).trans (Nat.le_add_left _ _)
    | inr h =>
      rw [max_eq_left h]
      exact Nat.le_add_right _ _
  exact binary_add' acc (const 1)

attribute [local irreducible] encode scale opening

theorem automatic_poly : ComputableInPolyTime automatic R C := by
  unfold automatic
  exact encode_poly.comp (id'.prod (scale_poly.prod opening_poly))

end BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid
