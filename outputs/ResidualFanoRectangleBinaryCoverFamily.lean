import ResidualFanoRectangleBinaryCoverLower
import ResidualFanoRectangleBinaryWiringNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryCoverLower.FanoFamily

open Cslib.Logic.PL
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 2300000
set_option maxRecDepth 7200

def originAt (i j : Nat) : Nat := 3*i+j

def origin {n : Nat} (x : Coordinate n) : Nat := originAt x.1.val x.2.val

def externalAt (i j : Nat) : Nat := BinaryWiring.sharedName (originAt i j)

def external {n : Nat} (x : Coordinate n) : Nat := externalAt x.1.val x.2.val

def row (i : Nat) : Clause Nat := [(originAt i 0,true),(originAt i 1,true),(originAt i 2,true)]

def source (n : Nat) : CNF Nat := (List.range n).map row

def raw (n : Nat) : CNF Nat := BinaryWiring.encodeAt 5 (source n)

private theorem origin_injective (n : Nat) : Function.Injective (origin (n := n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  change 3*i.val+a.val = 3*j.val+b.val at same
  have ai := a.isLt
  have bi := b.isLt
  have indexEq : i = j := Fin.ext (by omega)
  have portEq : a = b := Fin.ext (by omega)
  exact Prod.ext indexEq portEq

theorem source_exact_three (n : Nat) : (source n).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply Clause.isExactThreeDistinct_iff.mpr
  refine ⟨(originAt i 0,true),(originAt i 1,true),(originAt i 2,true),rfl,?_,?_,?_⟩ <;>
    simp [originAt]

private theorem row_NAE (i : Nat) (a : Nat → Bool) :
    ((row i).eval a = true ∧ (row i).eval (fun v => !(a v)) = true) ↔
      a (originAt i 0) ≠ a (originAt i 2) ∨ a (originAt i 1) ≠ a (originAt i 2) := by
  cases ha : a (originAt i 0) <;> cases hb : a (originAt i 1) <;> cases hc : a (originAt i 2) <;>
    simp [row,Clause.eval_cons,Clause.eval_nil,Literal.eval,ha,hb,hc]

theorem source_eval (n : Nat) (a : Nat → Bool) :
    (source n).evalNAE a = true ↔ Holds (fun x : Coordinate n => a (origin x)) := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff,Holds]
  constructor
  · rintro ⟨left,right⟩ i
    have used : row i.val ∈ source n := List.mem_map_of_mem (List.mem_range.mpr i.isLt)
    exact (row_NAE i.val a).mp ⟨left _ used,right _ used⟩
  · intro all
    have pair (r : Clause Nat) (used : r ∈ source n) :
        r.eval a = true ∧ r.eval (fun v => !(a v)) = true := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      exact (row_NAE i a).mpr (all ⟨i,List.mem_range.mp hi⟩)
    exact ⟨fun r used => (pair r used).1,fun r used => (pair r used).2⟩

theorem raw_projection_exact {n : Nat} (a : Assignment n) :
    a ∈ Projection external (raw n) ↔ Holds a := by
  constructor
  · rintro ⟨w,model,outer⟩
    let rawValues (v : Nat) := w (BinaryWiring.sharedName v)
    have old := (BinaryWiring.encodeAt_eval (Or.inr (Or.inl rfl)) (source n) w).mp model
    have prior := (BinaryWiring.encode_project (source_exact_three n) rawValues).mp ⟨w,fun _ => rfl,old⟩
    have values : (fun x : Coordinate n => rawValues (origin x)) = a := funext outer
    simpa only [values] using (source_eval n rawValues).mp prior
  · intro good
    classical
    let lifted (v : Nat) : Bool :=
      if h : ∃ x : Coordinate n, origin x = v then a h.choose else false
    have reads (x : Coordinate n) : lifted (origin x) = a x := by
      let existsHere : ∃ y : Coordinate n, origin y = origin x := ⟨x,rfl⟩
      have same := origin_injective n existsHere.choose_spec
      simp only [lifted,dite_eq_left existsHere,same]
    have sourceModel : (source n).evalNAE lifted = true := by
      apply (source_eval n lifted).mpr
      rw [funext reads]
      exact good
    obtain ⟨w,same,model⟩ := (BinaryWiring.encode_project (source_exact_three n) lifted).mpr sourceModel
    exact ⟨w,(BinaryWiring.encodeAt_eval (Or.inr (Or.inl rfl)) (source n) w).mpr model,
      fun x => (same (origin x)).trans (reads x)⟩

private theorem uniform_flatMap_length {A B : Type} (xs : List A) (emit : A → List B) (k : Nat)
    (uniform : ∀ x ∈ xs,(emit x).length = k) : (xs.flatMap emit).length = k*xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [uniform x List.mem_cons_self,ih (fun y hy => uniform y (List.mem_cons_of_mem _ hy)),Nat.add_comm]

theorem raw_length (n : Nat) : (raw n).length = 18*n := by
  have outer : (BinaryWiring.exteriorAt 5 (source n)).length = 6*n := by
    unfold BinaryWiring.exteriorAt
    rw [uniform_flatMap_length _ _ 6 (fun q _ => by rfl),List.length_zipIdx]
    simp [source]
  have inner : (Overlap.packetBank (BinaryWiring.packets (source n))).length = 12*n := by
    unfold Overlap.packetBank
    rw [uniform_flatMap_length _ _ 12 (fun s _ => by rfl)]
    simp [BinaryWiring.packets,source]
  rw [raw,BinaryWiring.encodeAt,List.length_append,outer,inner]
  omega

theorem raw_binary_cover_lower (n : Nat) (branches : List (CNF Nat))
    (width : ∀ g ∈ branches,∀ r ∈ g,r.length ≤ 2)
    (exactCover : ∀ a : Assignment n,
      a ∈ Projection external (raw n) ↔ ∃ g ∈ branches,a ∈ Projection external g) :
    3^n ≤ branches.length * 2^n :=
  explicit_binary_cover_lower external branches width
    (fun a => (raw_projection_exact a).symm.trans (exactCover a))

def alternatives (i : Nat) : List (CNF Nat) :=
  [CommonQuotient.rows (externalAt i 0) (externalAt i 2) true,
   CommonQuotient.rows (externalAt i 1) (externalAt i 2) true]

def factored (n : Nat) : List (List (CNF Nat)) := (List.range n).map alternatives

private theorem unequal_eval (v : Nat → Bool) (x y : Nat) :
    (CommonQuotient.rows x y true).eval v = true ↔ v x ≠ v y := by
  rw [CommonQuotient.rows_eval]
  cases v x <;> cases v y <;> simp [SignedPropagationSubstitution.signedValue]

private theorem alternatives_exact (v : Nat → Bool) (i : Nat) :
    (∃ f ∈ alternatives i,f.eval v = true) ↔
      v (externalAt i 0) ≠ v (externalAt i 2) ∨ v (externalAt i 1) ≠ v (externalAt i 2) := by
  simp [alternatives,unequal_eval]

theorem factored_exact (n : Nat) (visible : Nat → Bool) :
    (fun x : Coordinate n => visible (external x)) ∈ Projection external (raw n) ↔
      ∀ factor ∈ factored n,∃ g ∈ factor,g.eval visible = true := by
  rw [raw_projection_exact]
  simp only [factored,List.forall_mem_map,List.mem_range,alternatives_exact,Holds]
  exact ⟨fun all i hi => all ⟨i,hi⟩,fun all i => all i.val i.isLt⟩

theorem factored_size (n : Nat) : (factored n).length = n ∧
    ∀ group ∈ factored n,group.length = 2 ∧
      ∀ g ∈ group,g.length = 2 ∧ ∀ r ∈ g,r.length = 2 := by
  constructor
  · simp [factored]
  · intro group used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    constructor
    · rfl
    · intro g one
      simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl <;> simp [CommonQuotient.rows]

def candidateSize (f : CNF Nat) : Nat := f.length / 18

/-- Recognize the exact constructed family and keep the local binary alternatives grouped. -/
def compile (f : CNF Nat) : Option (List (List (CNF Nat))) :=
  let n := candidateSize f
  if raw n == f then some (factored n) else none

theorem candidateSize_raw (n : Nat) : candidateSize (raw n) = n := by
  rw [candidateSize,raw_length]
  omega

theorem compile_raw (n : Nat) : compile (raw n) = some (factored n) := by
  simp [compile,candidateSize_raw]

theorem compile_some_iff (f : CNF Nat) (groups : List (List (CNF Nat))) :
    compile f = some groups ↔ ∃ n, f = raw n ∧ groups = factored n := by
  constructor
  · intro compiled
    dsimp only [compile] at compiled
    split at compiled
    · rename_i same
      exact ⟨candidateSize f,(beq_iff_eq.mp same).symm,(Option.some.inj compiled).symm⟩
    · cases compiled
  · rintro ⟨n,rfl,rfl⟩
    exact compile_raw n

section BitTime

attribute [local irreducible] ComputableInPolyTime

private theorem originAt_poly (j : Nat) :
    ComputableInPolyTime (fun i => originAt i j) encUnary encNat :=
  (binary_add' (binary_mul' (const 3) id') (const j)).comp unary_to_binary

private theorem externalAt_poly (j : Nat) :
    ComputableInPolyTime (fun i => externalAt i j) encUnary encNat :=
  binary_mul' (const 2) (originAt_poly j)

private theorem row_poly : ComputableInPolyTime row encUnary BatchBinary.encRow := by
  let positive (j : Nat) := (originAt_poly j).prod (const (encOut := encBool) true)
  exact cons' (positive 0) (cons' (positive 1) (cons' (positive 2) (const [])))

theorem raw_poly : ComputableInPolyTime raw encUnary encCNF :=
  (BinaryWiring.encodeAt_poly 5).comp ((map row_poly).comp (unary_range' id'))

private theorem alternative_poly (j : Nat) : ComputableInPolyTime
    (fun i => CommonQuotient.rows (externalAt i j) (externalAt i 2) true) encUnary encCNF := by
  let emit (polarity : Bool) :=
    cons' ((externalAt_poly j).prod (const (encOut := encBool) polarity))
      (cons' ((externalAt_poly 2).prod (const (encOut := encBool) polarity)) (const []))
  exact cons' (emit false) (cons' (emit true) (const []))

private theorem alternatives_poly : ComputableInPolyTime alternatives encUnary (encList encCNF) :=
  cons' (alternative_poly 0) (cons' (alternative_poly 1) (const []))

theorem factored_poly : ComputableInPolyTime factored encUnary (encList (encList encCNF)) :=
  (map alternatives_poly).comp (unary_range' id')

theorem compile_poly :
    ComputableInPolyTime compile encCNF (encOption (encList (encList encCNF))) := by
  let count := (unary_div_const 18).comp (length_list BatchBinary.encRow)
  let emit := (optionSome (encList (encList encCNF))).comp (factored_poly.comp count)
  exact (beq (raw_poly.comp count) id').ite emit (const none)

end BitTime

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryCoverLower.FanoFamily
