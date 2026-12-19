import ResidualGuardedParityGraph

/-! Adjoin a ground vertex to turn every column of support at most two into an edge. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityGraph

open AffinePivotDefect (F₂ bit_cases)
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def liftGround : Word V →ₗ[F₂] Word (Option V) :=
  LinearMap.pi (fun | none => sumAt (Finset.univ : Finset V) | some v => LinearMap.proj v)

omit [DecidableEq V] in
@[simp] theorem lift_some (z : Word V) (v : V) : liftGround z (some v) = z v := rfl

omit [DecidableEq V] in
theorem lift_none (z : Word V) : liftGround z none = sumAt Finset.univ z := rfl

omit [DecidableEq V] in
theorem lift_injective : Function.Injective (liftGround (V := V)) := by
  intro z w same
  funext v
  exact congrFun same (some v)

def rowSupport (z : Word V) : Finset V := Finset.univ.filter fun v => z v = 1

omit [DecidableEq V] in
@[simp] theorem mem_rowSupport (z : Word V) (v : V) : v ∈ rowSupport z ↔ z v = 1 := by
  simp [rowSupport]

omit [DecidableEq V] in
private theorem word_eq_of_support {x y : Word V} (same : rowSupport x = rowSupport y) : x = y := by
  funext v
  have eq : x v = 1 ↔ y v = 1 := by rw [← mem_rowSupport,← mem_rowSupport,same]
  rcases bit_cases (x v) with a | a <;> rcases bit_cases (y v) with b | b <;> simp_all

private theorem lift_basis (v : V) : liftGround (basisBit v) = edgeVector (some v,none) := by
  funext k
  cases k with
  | none =>
    rw [lift_none,sumAt_basis]
    simp [edgeVector,basisBit]
  | some w =>
    by_cases h : w = v <;> simp [edgeVector,basisBit,h]

private theorem lift_basis_pair (v w : V) :
    liftGround (basisBit v + basisBit w) = edgeVector (some v,some w) := by
  rw [map_add,lift_basis,lift_basis]
  funext k
  cases k with
  | none =>
    simp only [edgeVector,Pi.add_apply,basisBit,Pi.single_eq_of_ne (Option.some_ne_none _).symm,
      Pi.single_eq_same,zero_add,add_zero]
    decide
  | some u => simp [edgeVector,basisBit]

theorem lift_column_is_edge {z : Word V} (cap : (rowSupport z).card ≤ 2) :
    ∃ e : Option V × Option V, liftGround z = edgeVector e := by
  have cards : (rowSupport z).card = 0 ∨ (rowSupport z).card = 1 ∨ (rowSupport z).card = 2 := by omega
  rcases cards with empty | singleton | pair
  · have isZero : z = 0 := by
      apply word_eq_of_support
      rw [Finset.card_eq_zero.mp empty]
      ext v
      simp
    refine ⟨(none,none),?_⟩
    rw [isZero,map_zero]
    funext k
    cases k with
    | none =>
      simp only [edgeVector,basisBit,Pi.add_apply,Pi.single_eq_same,Pi.zero_apply]
      decide
    | some u => simp [edgeVector,basisBit]
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp singleton
    have isBasis : z = basisBit v := by
      apply word_eq_of_support
      rw [hv]
      ext u
      by_cases eq : u = v <;> simp [basisBit,eq]
    exact ⟨(some v,none),isBasis ▸ lift_basis v⟩
  · obtain ⟨v,w,ne,hvw⟩ := Finset.card_eq_two.mp pair
    have isPair : z = basisBit v + basisBit w := by
      apply word_eq_of_support
      rw [hvw]
      ext u
      by_cases first : u = v
      · subst u
        simp [basisBit,ne]
      by_cases second : u = w
      · subst u
        simp [basisBit,first]
      simp [basisBit,first,second]
    exact ⟨(some v,some w),isPair ▸ lift_basis_pair v w⟩

theorem sparse_span_exact (xs : Finset Nat) (cols : Nat → Word V)
    (cap : ∀ x ∈ xs, (rowSupport (cols x)).card ≤ 2) :
    ∃ ends : Nat → Option V × Option V,
      (∀ x ∈ xs, liftGround (cols x) = edgeVector (ends x)) ∧
      ∀ z, z ∈ Submodule.span F₂ (cols '' (↑xs : Set Nat)) ↔
        Balanced (xs.image ends) (liftGround z) := by
  classical
  let ends (x : Nat) := if h : x ∈ xs then (lift_column_is_edge (cap x h)).choose else (none,none)
  have hit (x : Nat) (hx : x ∈ xs) : liftGround (cols x) = edgeVector (ends x) := by
    simpa only [ends,dite_eq_left hx] using (lift_column_is_edge (cap x hx)).choose_spec
  refine ⟨ends,hit,fun z => ?_⟩
  have imageEq :
      (liftGround : Word V → Word (Option V)) '' (cols '' (↑xs : Set Nat)) =
        edgeVector '' (↑(xs.image ends) : Set (Option V × Option V)) := by
    ext w
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨ends x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,(hit x hx).symm⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact ⟨cols x,⟨x,hx,rfl⟩,hit x hx⟩
  rw [← incidence_span_exact,← imageEq,← Submodule.map_span]
  constructor
  · exact fun h => ⟨z,h,rfl⟩
  · rintro ⟨w,hw,eq⟩
    exact (lift_injective eq) ▸ hw

open Cslib.Logic.PL
open Cofactor (Assignment)
open JointParitySpan (column enabled syndrome)
open PrivateParity (hidden guards exterior)

theorem evaluate_graph {q : Cofactor.AffineHorn.Query} (xs : TernaryTable.Sample)
    (shape : ∀ c ∈ q.1.2, (hidden (q.2,c)).length ≤ 1)
    (cap : ∀ v ∈ enabled q.2 q.1.2 (TernaryTable.assignment xs), (rowSupport (column q.1.1 v)).card ≤ 2) :
    let a := TernaryTable.assignment xs
    ∃ ends : Nat → Option (Fin q.1.1.length) × Option (Fin q.1.1.length),
      (∀ v ∈ enabled q.2 q.1.2 a, liftGround (column q.1.1 v) = edgeVector (ends v)) ∧
      (Cofactor.AffineHorn.JointParity.evaluate (q,xs) = some true ↔
        ∃ idle : Assignment, (∀ g ∈ guards (q.2,q.1.2), g.2.eval a ≠ true → idle g.1.1 = g.1.2) ∧
          (exterior (q.2,q.1.2)).eval a = true ∧
            Balanced ((enabled q.2 q.1.2 a).image ends) (liftGround (syndrome q.1.1 q.2 idle a))) := by
  dsimp only
  obtain ⟨ends,columns,exactSpan⟩ := sparse_span_exact _ (column q.1.1) cap
  refine ⟨ends,columns,(JointParitySpan.evaluate_span xs shape).trans ?_⟩
  exact exists_congr fun idle => Iff.rfl.and (Iff.rfl.and (exactSpan _))

end CanonicalResidual.PhaseJoin.GuardedParityGraph

#print axioms CanonicalResidual.PhaseJoin.GuardedParityGraph.sparse_span_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityGraph.evaluate_graph
