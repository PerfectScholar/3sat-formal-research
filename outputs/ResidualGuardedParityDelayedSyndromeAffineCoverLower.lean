import ResidualGuardedParityDelayedSyndromeAffineSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Some finite signature sets require exponentially many affine options in every exact cover. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open AffineRows (Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL
open scoped BigOperators

namespace CoverLower

abbrev Block := Bool × Bool
abbrev Word (m : Nat) := Fin m → Block

def legalPair : Finset Block := {(false,false),(false,true),(true,false)}

private theorem legalPair_card : legalPair.card = 3 := by decide

def legalCube (m : Nat) : Finset (Word m) := Fintype.piFinset (fun _ => legalPair)

theorem legalCube_card (m : Nat) : (legalCube m).card = 3^m := by
  rw [legalCube,Fintype.card_piFinset_const,legalPair_card]

def mix {m : Nat} (a b c : Word m) : Word m := fun i =>
  ((a i).1 + (b i).1 + (c i).1,(a i).2 + (b i).2 + (c i).2)

def embed {m : Nat} (u : Word m) : Assignment := fun j =>
  if inside : j/2 < m then
    let pair := u ⟨j/2,inside⟩
    if j%2=0 then pair.1 else pair.2
  else false

def clauses (m : Nat) : CNF Nat := (List.range m).map (fun i => [(2*i,false),(2*i+1,false)])

private theorem embed_first {m : Nat} (u : Word m) (i : Fin m) : embed u (2*i.val) = (u i).1 := by
  have slot : 2*i.val/2=i.val := by omega
  have flag : (2*i.val)%2=0 := by omega
  simp only [embed,slot,dite_eq_left i.isLt,flag,ite_true]

private theorem embed_second {m : Nat} (u : Word m) (i : Fin m) : embed u (2*i.val+1) = (u i).2 := by
  have slot : (2*i.val+1)/2=i.val := by omega
  have flag : ¬ (2*i.val+1)%2=0 := by omega
  simp only [embed,slot,dite_eq_left i.isLt,ite_eq_right flag]

theorem clauses_exact {m : Nat} (u : Word m) : (clauses m).eval (embed u) = true ↔ u ∈ legalCube m := by
  have pair (i : Fin m) :
      Clause.eval (embed u) [(2*i.val,false),(2*i.val+1,false)] = true ↔ u i ∈ legalPair := by
    simp only [Clause.eval_eq_true_iff,List.mem_cons,List.not_mem_nil,or_false]
    have form : (∃ l : Literal Nat, (l=(2*i.val,false) ∨ l=(2*i.val+1,false)) ∧ embed u l.1=l.2) ↔
        (u i).1=false ∨ (u i).2=false := by
      constructor
      · rintro ⟨l,rfl | rfl,h⟩
        · exact .inl ((embed_first u i).symm.trans h)
        · exact .inr ((embed_second u i).symm.trans h)
      · rintro (p|q)
        · exact ⟨_,.inl rfl,(embed_first u i).trans p⟩
        · exact ⟨_,.inr rfl,(embed_second u i).trans q⟩
    refine form.trans ?_
    generalize u i = p
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> decide
  rw [CNF.eval_eq_true_iff]
  simp only [clauses,List.forall_mem_map,List.mem_range,legalCube,Fintype.mem_piFinset]
  exact ⟨fun h i => (pair i).mp (h i.val i.isLt),fun h i hi => (pair ⟨i,hi⟩).mpr (h ⟨i,hi⟩)⟩

private theorem embed_mix {m : Nat} (a b c : Word m) :
    embed (mix a b c) = Quotient.shift (Quotient.shift (embed a) (embed b)) (embed c) := by
  funext j
  by_cases inside : j/2 < m
  · by_cases first : j%2=0 <;> simp [embed,mix,Quotient.shift,inside,first]
  · simp only [embed,Quotient.shift,dite_eq_right inside]
    rfl

def points (m : Nat) (F : Equations) : Finset (Word m) :=
  Finset.univ.filter (fun u => AffineRows.test F (embed u) = true)

private theorem points_exact {m : Nat} {F : Equations} {u : Word m} :
    u ∈ points m F ↔ F.Holds (embed u) := by
  simp only [points,Finset.mem_filter,Finset.mem_univ,true_and,AffineRows.test_exact]

private theorem points_mix {m : Nat} {F : Equations} {a b c : Word m}
    (ha : a ∈ points m F) (hb : b ∈ points m F) (hc : c ∈ points m F) : mix a b c ∈ points m F := by
  apply points_exact.mpr
  intro e present
  change Periods.linear e.vars (embed (mix a b c)) = e.rhs
  rw [embed_mix,Quotient.linear_shift,Quotient.linear_shift]
  have sa : Periods.linear e.vars (embed a) = e.rhs := points_exact.mp ha e present
  have sb : Periods.linear e.vars (embed b) = e.rhs := points_exact.mp hb e present
  have sc : Periods.linear e.vars (embed c) = e.rhs := points_exact.mp hc e present
  rw [sa,sb,sc]
  cases e.rhs <;> rfl

private theorem projection_small (m : Nat) (F : Equations) (valid : points m F ⊆ legalCube m) (i : Fin m) :
    ((points m F).image (fun u => u i)).card ≤ 2 := by
  let projection := (points m F).image (fun u => u i)
  have subset : projection ⊆ legalPair := by
    intro p mem
    obtain ⟨u,ok,rfl⟩ := Finset.mem_image.mp mem
    exact Fintype.mem_piFinset.mp (valid ok) i
  by_contra h
  change ¬ projection.card ≤ 2 at h
  have join : projection = legalPair := Finset.eq_of_subset_of_card_le subset (by rw [legalPair_card]; omega)
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (join ▸ (by decide : (false,false) ∈ legalPair) : (false,false) ∈ projection)
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp (join ▸ (by decide : (false,true) ∈ legalPair) : (false,true) ∈ projection)
  obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp (join ▸ (by decide : (true,false) ∈ legalPair) : (true,false) ∈ projection)
  have ok := Fintype.mem_piFinset.mp (valid (points_mix ha hb hc)) i
  have bad : (mix a b c) i = (true,true) := by rw [mix,ea,eb,ec]; rfl
  rw [bad] at ok
  exact (by decide : (true,true) ∉ legalPair) ok

theorem points_card (m : Nat) (F : Equations) (valid : points m F ⊆ legalCube m) :
    (points m F).card ≤ 2^m := by
  let projection (i : Fin m) := (points m F).image (fun u => u i)
  have contained : points m F ⊆ Fintype.piFinset projection := by
    intro u hu
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  calc
    (points m F).card ≤ (Fintype.piFinset projection).card := Finset.card_le_card contained
    _ = ∏ i, (projection i).card := Fintype.card_piFinset projection
    _ ≤ ∏ _i : Fin m, 2 := Finset.prod_le_prod (fun i _ => projection_small m F valid i)
    _ = 2^m := by simp

theorem affine_cover_lower (m : Nat) (C : Cover)
    (exactOn : ∀ u : Word m, Represents C (embed u) ↔ u ∈ legalCube m) :
    3^m ≤ C.length*2^m := by
  classical
  have cover : legalCube m ⊆ C.toFinset.biUnion (points m) := by
    intro u legal
    obtain ⟨F,listed,holds⟩ := (exactOn u).mpr legal
    exact Finset.mem_biUnion.mpr ⟨F,List.mem_toFinset.mpr listed,points_exact.mpr holds⟩
  have each (F : Equations) (hF : F ∈ C.toFinset) : (points m F).card ≤ 2^m := by
    apply points_card
    intro u sat
    exact (exactOn u).mp ⟨F,List.mem_toFinset.mp hF,points_exact.mp sat⟩
  rw [← legalCube_card]
  exact (Finset.card_le_card cover).trans ((Finset.card_biUnion_le_card_mul C.toFinset (points m) _ each).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le C)))

theorem clauses_affine_cover_lower (m : Nat) (C : Cover)
    (exactOn : ∀ a, Represents C a ↔ (clauses m).eval a = true) : 3^m ≤ C.length*2^m :=
  affine_cover_lower m C (fun u => (exactOn (embed u)).trans (clauses_exact u))

end CoverLower

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.CoverLower.points_card
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.CoverLower.affine_cover_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.CoverLower.clauses_affine_cover_lower
