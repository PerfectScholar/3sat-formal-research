import ResidualSignedTwoSlackMatrix

namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib Cslib.Logic.PL Cslib.LinearAlgebra Matrix
open scoped BigOperators Matrix
open SingleSlack (Indices free kernel_coord_zero Nonnegative row_sum_at assign_nonnegative)

set_option maxHeartbeats 4200000

def rightBasis (p : Problem) : List (List ℚ) := ratKernelBasis (joined p)

def marked (p : Problem) : List Nat :=
  let vecs := rightBasis p
  ((columns p).zipIdx.filter fun e => vecs.any (fun word => word.getD e.2 0 != 0)).map Prod.fst

private theorem live_columns (p : Problem) (v : Nat) : v ∈ marked p ↔
    ∃ i : Fin (columns p).length, (columns p)[i.val] = v ∧ ¬ free (rightBasis p) i.val = true := by
  have active (k : Nat) : (rightBasis p).any (fun word => word.getD k 0 != 0) = true ↔
      ¬ free (rightBasis p) k = true := by
    simp only [free,List.any_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne]
    push Not
    rfl
  constructor
  · intro hv
    obtain ⟨⟨w,k⟩,used,same⟩ := List.mem_map.mp hv
    change w = v at same
    subst w
    obtain ⟨slot,has⟩ := List.mem_filter.mp used
    obtain ⟨hk,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp slot)
    exact ⟨⟨k,hk⟩,read,(active k).mp has⟩
  · rintro ⟨i,read,has⟩
    have slot : (v,i.val) ∈ (columns p).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by
      change (columns p)[i.val]? = some v
      rw [List.getElem?_eq_getElem i.isLt,read])
    exact List.mem_map.mpr ⟨(v,i.val),List.mem_filter.mpr ⟨slot,(active i.val).mpr has⟩,rfl⟩

theorem marked_exact (p : Problem) (v : Nat) : v ∈ marked p ↔ ∃ x, Admissible p x ∧ interpret p x v ≠ 0 := by
  have test (i : Fin (columns p).length) : (¬ free (rightBasis p) i.val = true) ↔
      ∃ x, Admissible p x ∧ x i ≠ 0 := by
    simp only [free,rightBasis,List.all_eq_true,beq_iff_eq]
    change (¬ ∀ w ∈ ratKernelBasis (joined p), w.getD (Fin.castAdd p.1.length i).val 0 = 0) ↔ _
    rw [kernel_coord_zero (joined p) (Fin.castAdd p.1.length i)]
    push Not
    exact two_support p i
  rw [live_columns]
  constructor
  · rintro ⟨i,read,has⟩
    obtain ⟨x,ok,nonzero⟩ := (test i).mp has
    refine ⟨x,ok,?_⟩
    rw [← read,interpret_at]
    exact nonzero
  · rintro ⟨x,ok,nonzero⟩
    have appears : v ∈ columns p := by
      by_contra out
      exact nonzero (interpret_outside p x out)
    obtain ⟨i,hi,read⟩ := List.getElem_of_mem appears
    refine ⟨⟨i,hi⟩,read,(test ⟨i,hi⟩).mpr ⟨x,ok,?_⟩⟩
    intro same
    apply nonzero
    rw [← read]
    exact (interpret_at p x ⟨i,hi⟩).trans same

theorem admissible_nonnegative {p : Problem} {x : Vec p} (valid : Admissible p x) :
    Nonnegative p.1 (interpret p x) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
  rw [← row_sum_at p x ⟨i,hi⟩]
  have single_nonneg (j : Indices p) (t : ℚ) (ht : 0 < t) :
      0 ≤ (Pi.single j t : Indices p → ℚ) ⟨i,hi⟩ := by
    by_cases eq : j = ⟨i,hi⟩
    · subst j
      simpa using ht.le
    · simp [Pi.single_eq_of_ne (Ne.symm eq)]
  rcases valid with hz | ⟨j,t,ht,eq⟩ | ⟨j,k,t,u,_,ht,hu,eq⟩
  · rw [hz]
    rfl
  · rw [eq]
    exact single_nonneg j t ht
  · rw [eq,Pi.add_apply]
    exact add_nonneg (single_nonneg j t ht) (single_nonneg k u hu)

private theorem witnesses (p : Problem) : ∃ D : List Direction,
    (∀ z ∈ D, Nonnegative p.1 z) ∧ ∀ v, v ∈ marked p ↔ active D v := by
  classical
  have each (v : {v // v ∈ marked p}) := (marked_exact p v.val).mp v.property
  let picked (v : {v // v ∈ marked p}) := interpret p (Classical.choose (each v))
  refine ⟨(marked p).attach.map picked,?_ ,?_⟩
  · intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact admissible_nonnegative (Classical.choose_spec (each v)).1
  · intro v
    constructor
    · intro hv
      let here : {v // v ∈ marked p} := ⟨v,hv⟩
      exact ⟨picked here,List.mem_map_of_mem (List.mem_attach ..),(Classical.choose_spec (each here)).2⟩
    · rintro ⟨z,live,nonzero⟩
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp live
      exact (marked_exact p v).mpr ⟨_,(Classical.choose_spec (each w)).1,nonzero⟩

def erase (p : Problem) : CNF Nat :=
  let support := marked p
  p.1.filter fun c => !(c.any (fun l => support.contains l.1))

theorem erase_projection_exact (p : Problem) (a : Nat → Bool) :
    (erase p).eval a = true ↔ ∃ b : Nat → Bool, p.1.eval b = true ∧ ∀ v ∉ marked p,b v = a v := by
  obtain ⟨D,valid,characterize⟩ := witnesses p
  have touched (r : Clause Nat) : r.any (fun l => (marked p).contains l.1) = true ↔
      ∃ l ∈ r, active D l.1 := by simp only [List.any_eq_true,List.contains_iff_mem,characterize]
  constructor
  · intro yes
    obtain ⟨b,agree,assigned⟩ := assign_nonnegative _ _ valid a
    have outside (v : Nat) (notMarked : v ∉ marked p) : b v = a v := agree v (fun h => notMarked ((characterize v).mpr h))
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_),outside⟩
    cases hit : r.any (fun l => (marked p).contains l.1) with
    | true => exact assigned r hr ((touched r).mp hit)
    | false =>
      have found : r ∈ erase p := List.mem_filter.mpr ⟨hr,by rw [hit]; rfl⟩
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r found)
      have absent : l.1 ∉ marked p := fun hv => Bool.false_ne_true (hit.symm.trans
        (List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hv⟩))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(outside _ absent).trans value⟩
  · rintro ⟨b,yes,agree⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨used,kept⟩ := List.mem_filter.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    have absent : l.1 ∉ marked p := by
      intro hv
      have hit : r.any (fun q => (marked p).contains q.1) = true :=
        List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hv⟩
      change (!(r.any (fun q => (marked p).contains q.1))) = true at kept
      rw [hit] at kept
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agree _ absent).symm.trans value⟩

theorem erase_sat (p : Problem) : (erase p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨b,yes,_⟩ := (erase_projection_exact p a).mp holds
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(erase_projection_exact p a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

#print axioms marked_exact
#print axioms admissible_nonnegative
#print axioms erase_projection_exact

end CanonicalResidual.SignedKernelAutarky.TwoSlack

