import ResidualAffineWidthTwo
import ResidualGuardedParityDelayedAffineLower
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Select independent augmented equations by skipping affine consequences. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffinePivotDefect (F₂)
open AffineLower (bit bit_add bit_injective)
open Cslib.Logic.PL

def insert (G : Equations) (e : Eqn) : Equations :=
  if AffineWidthTwo.implies (G,e) then G else e::G

theorem insert_exact (G : Equations) (e : Eqn) (a : Assignment) :
    (insert G e).Holds a ↔ e.Holds a ∧ G.Holds a := by
  unfold insert
  split
  · rename_i known
    exact ⟨fun h => ⟨(AffineWidthTwo.implies_exact _ _).mp known a h,h⟩,And.right⟩
  · simp only [AffineSystem.Holds,List.forall_mem_cons]

private theorem insert_sub (G : Equations) (e : Eqn) : insert G e ⊆ e::G := by
  unfold insert
  split
  · exact fun _ h => List.mem_cons_of_mem _ h
  · exact fun _ h => h

theorem insert_length (G : Equations) (e : Eqn) : (insert G e).length ≤ G.length+1 := by
  unfold insert
  split
  · exact Nat.le_succ _
  · exact le_rfl

def compact (G : Equations) : Equations := G.foldl insert []

theorem compact_exact (G : Equations) (a : Assignment) : (compact G).Holds a ↔ G.Holds a := by
  have loop (G t : Equations) : (G.foldl insert t).Holds a ↔ t.Holds a ∧ G.Holds a := by
    induction G generalizing t with
    | nil => simp [AffineSystem.Holds]
    | cons e G ih =>
      rw [List.foldl_cons,ih,insert_exact]
      have tail : AffineSystem.Holds (e::G) a ↔ e.Holds a ∧ AffineSystem.Holds G a := by
        simp only [AffineSystem.Holds,List.forall_mem_cons]
      rw [tail]
      tauto
  have empty : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  simpa only [compact,empty,true_and] using loop G []

theorem compact_sub (G : Equations) : compact G ⊆ G := by
  have loop (G t : Equations) : G.foldl insert t ⊆ t++G := by
    induction G generalizing t with
    | nil => simp
    | cons e G ih =>
      intro r hr
      rcases List.mem_append.mp (ih (insert t e) hr) with kept | later
      · exact (List.mem_cons.mp (insert_sub t e kept)).elim
          (fun h => List.mem_append_right _ (List.mem_cons.mpr (.inl h))) (List.mem_append_left _)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ later)
  exact loop G []

theorem compact_length (G : Equations) : (compact G).length ≤ G.length := by
  have loop (G t : Equations) : (G.foldl insert t).length ≤ t.length+G.length := by
    induction G generalizing t with
    | nil => simp
    | cons e G ih =>
      have next := (ih (insert t e)).trans (Nat.add_le_add_right (insert_length t e) G.length)
      simpa only [List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next
  simpa only [compact,List.length_nil,Nat.zero_add] using loop G []

abbrev Aug := (Option Nat → F₂) →ₗ[F₂] F₂

def augmented (e : Eqn) : Aug :=
  (e.vars.map (fun v => LinearMap.proj (some v))).sum + bit e.rhs • LinearMap.proj none

def family (G : Equations) (i : Fin G.length) : Aug := augmented G[i]

def rowSpace (G : Equations) : Submodule F₂ Aug := Submodule.span F₂ (Set.range (family G))

noncomputable def augmentedRank (G : Equations) : Nat := Module.finrank F₂ (rowSpace G)

private def point (a : Assignment) : Option Nat → F₂
  | none => 1
  | some v => bit (a v)

private def eval (a : Assignment) : Aug →ₗ[F₂] F₂ where
  toFun L := L (point a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_exact (e : Eqn) (a : Assignment) : eval a (augmented e) = 0 ↔ e.Holds a := by
  have left (vs : List Nat) :
      ((vs.map (fun v => LinearMap.proj (R := F₂) (φ := fun _ : Option Nat => F₂) (some v))).sum)
        (point a) = bit (vs.map a).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.proj_apply,point,bit_add,ih]
  change (augmented e) (point a) = 0 ↔ _
  simp only [augmented,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,point,smul_eq_mul,mul_one,left,
    AffineEquation.Holds]
  generalize (e.vars.map a).sum = x
  generalize e.rhs = y
  cases x <;> cases y <;> decide

private theorem entails_of_span (G : Equations) (e : Eqn) (inside : augmented e ∈ rowSpace G) :
    AffineWidthTwo.implies (G,e) = true := by
  apply (AffineWidthTwo.implies_exact _ _).mpr
  intro a sat
  have vanishes : rowSpace G ≤ LinearMap.ker (eval a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((eval_exact G[i] a).mpr (sat _ (List.getElem_mem i.isLt)))
  exact (eval_exact e a).mp (LinearMap.mem_ker.mp (vanishes inside))

private theorem family_cons (e : Eqn) (G : Equations) : family (e::G) = Fin.cons (augmented e) (family G) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [family]

theorem compact_independent (G : Equations) : LinearIndependent F₂ (family (compact G)) := by
  have loop (G t : Equations) (independent : LinearIndependent F₂ (family t)) :
      LinearIndependent F₂ (family (G.foldl insert t)) := by
    induction G generalizing t with
    | nil => exact independent
    | cons e G ih =>
      apply ih
      by_cases known : AffineWidthTwo.implies (t,e) = true
      · rw [insert,ite_eq_left known]
        exact independent
      · rw [insert,ite_eq_right known,family_cons]
        exact independent.finCons (fun member => known (entails_of_span t e member))
  let : IsEmpty (Fin (([] : Equations).length)) := inferInstanceAs (IsEmpty (Fin 0))
  exact loop G [] (linearIndependent_empty_type : LinearIndependent F₂ (family []))

theorem compact_rank_bound (G : Equations) : (compact G).length ≤ augmentedRank G := by
  have included : rowSpace (compact G) ≤ rowSpace G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have old : (compact G)[i] ∈ G := compact_sub G (List.getElem_mem i.isLt)
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp old
    exact Submodule.subset_span ⟨⟨j,hj⟩,congrArg augmented eq⟩
  let : FiniteDimensional F₂ (rowSpace G) := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have rank := finrank_span_eq_card (compact_independent G)
  rw [Fintype.card_fin] at rank
  exact rank.ge.trans (Submodule.finrank_mono included)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis.compact_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis.compact_rank_bound
