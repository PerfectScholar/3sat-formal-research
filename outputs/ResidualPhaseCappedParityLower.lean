import ResidualPhaseCappedResolution
import ProjectedParityCNFLower

/-! The size of a completed parity projection is independent of the resolution order. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PolarityProjection (ChainVariable parity3CNF HasParityExtension)

def name (d : Nat) : ChainVariable d → Nat := Sum.elim Fin.val (fun j => d + j.val)

def numbered (d : Nat) : CNF Nat := (parity3CNF d).relabel (name d)

def hidden (d : Nat) : List Nat := (List.range (d+1)).map (fun j => d+j)

theorem mem_hidden {d v : Nat} : v ∈ hidden d ↔ d ≤ v ∧ v < 2*d+1 := by
  simp only [hidden,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨v-d,by omega,by omega⟩

def eraseCNF (f : CNF Nat) (order : List Nat) : CNF Nat :=
  order.foldl (fun now v => BoundedPivot.output (now,v)) f

theorem unchecked_ofCNF (f : CNF Nat) (order : List Nat) :
    unchecked (Budget.ofCNF f) order = Budget.ofCNF (eraseCNF f order) := by
  induction order generalizing f with
  | nil => rfl
  | cons v order ih =>
    simpa only [unchecked,eraseCNF,List.foldl_cons,Budget.resolve_ofCNF] using ih (BoundedPivot.output (f,v))

theorem erase_exact (f : CNF Nat) (order : List Nat) (a : Nat → Bool) :
    (eraseCNF f order).eval a = true ↔ ∃ b, Cofactor.AgreesOutside order b a ∧ f.eval b = true := by
  induction order using List.reverseRecOn generalizing a with
  | nil => exact Cofactor.project_exact (fun x => f.eval x) [] a
  | append_singleton order v ih =>
    have last : eraseCNF f (order ++ [v]) = BoundedPivot.output (eraseCNF f order,v) := by
      simp [eraseCNF,List.foldl_append]
    rw [last,BoundedPivot.output_exact]
    simp only [ih]
    rw [← Cofactor.split_witness (fun x => f.eval x) v order a]
    have same (w : Nat) : w ∈ v :: order ↔ w ∈ order ++ [v] := by simp [or_comm]
    simp only [Cofactor.AgreesOutside,same]

def visible (n v : Nat) : Fin (n+1) := ⟨v % (n+1),Nat.mod_lt _ (by omega)⟩

private theorem visible_on {n : Nat} (i : Fin (n+1)) : visible n i.val = i := by
  apply Fin.ext
  change i.val % (n+1) = i.val
  exact Nat.mod_eq_of_lt i.isLt

theorem visible_projection (n : Nat) (order : List Nat)
    (scope : ∀ v, v ∈ order ↔ v ∈ hidden (n+1)) (a : Fin (n+1) → Bool) :
    (eraseCNF (numbered (n+1)) order).eval (a ∘ visible n) = true ↔ HasParityExtension a := by
  rw [erase_exact]
  constructor
  · rintro ⟨b,same,model⟩
    let y (j : Fin (n+2)) := b (n+1+j.val)
    have assign : b ∘ name (n+1) = Sum.elim a y := by
      funext w
      cases w with
      | inl i =>
        have outside : i.val ∉ order := by
          intro used
          have low := (mem_hidden.mp ((scope _).mp used)).1
          exact (Nat.not_le_of_gt i.isLt) low
        change b i.val = a i
        rw [same _ outside]
        exact congrArg a (visible_on i)
      | inr j => rfl
    rw [numbered,CNF.eval_relabel,assign] at model
    exact ⟨y,model⟩
  · rintro ⟨y,model⟩
    let b (v : Nat) : Bool := if h : n+1 ≤ v ∧ v < 2*(n+1)+1 then
      y ⟨v-(n+1),by omega⟩ else a (visible n v)
    have stays : Cofactor.AgreesOutside order b (a ∘ visible n) := by
      intro v away
      have no : ¬ (n+1 ≤ v ∧ v < 2*(n+1)+1) := fun h => away ((scope _).mpr (mem_hidden.mpr h))
      change b v = a (visible n v)
      simp only [b,dite_eq_right no]
    have assign : b ∘ name (n+1) = Sum.elim a y := by
      funext w
      cases w with
      | inl i =>
        have no : ¬ (n+1 ≤ i.val ∧ i.val < 2*(n+1)+1) := fun h => (Nat.not_le_of_gt i.isLt) h.1
        change b i.val = a i
        simp only [b,dite_eq_right no]
        exact congrArg a (visible_on i)
      | inr j =>
        have hit : n+1 ≤ n+1+j.val ∧ n+1+j.val < 2*(n+1)+1 := by have lt := j.isLt; omega
        change b (n+1+j.val) = y j
        simp only [b,dite_eq_left hit]
        apply congrArg y
        apply Fin.ext
        change n+1+j.val-(n+1) = j.val
        omega
    refine ⟨b,stays,?_⟩
    rw [numbered,CNF.eval_relabel,assign]
    exact model

theorem order_clause_lower (n : Nat) (order : List Nat)
    (scope : ∀ v, v ∈ order ↔ v ∈ hidden (n+1)) :
    2^n ≤ (eraseCNF (numbered (n+1)) order).length := by
  let final := eraseCNF (numbered (n+1)) order
  have bound := ProjectedParityCNFLower.chain_projection_size n (final.relabel (visible n)) (fun a => by
    rw [CNF.eval_relabel]
    exact visible_projection n order scope a)
  simpa only [CNF.relabel,List.length_map] using bound

theorem order_resource_lower (n : Nat) (order : List Nat)
    (scope : ∀ v, v ∈ order ↔ v ∈ hidden (n+1)) :
    8 * 2^n + 12 ≤ Sparse.resource (unchecked (Budget.ofCNF (numbered (n+1))) order) := by
  rw [unchecked_ofCNF,Budget.resource_ofCNF]
  have bits := length_le_length_encList BatchBinary.encRow (eraseCNF (numbered (n+1)) order)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 ((order_clause_lower n order scope).trans bits)) 12

theorem checked_refuses (n limit : Nat) (order : List Nat)
    (scope : ∀ v, v ∈ order ↔ v ∈ hidden (n+1))
    (initial : Sparse.resource (Budget.ofCNF (numbered (n+1))) ≤ limit) (small : limit < 8 * 2^n + 12) :
    checked limit (Budget.ofCNF (numbered (n+1))) order = none := by
  cases result : checked limit (Budget.ofCNF (numbered (n+1))) order with
  | none => rfl
  | some out =>
    have eq := checked_unchecked result
    have room := checked_resource initial result
    have must := order_resource_lower n order scope
    rw [eq] at must
    exact False.elim (Nat.not_le_of_gt small (must.trans room))

end CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower.order_clause_lower
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower.checked_refuses
