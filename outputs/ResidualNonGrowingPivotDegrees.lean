import ResidualNonGrowingPivot

namespace CanonicalResidual.NonGrowingPivot

open Cslib.Logic.PL
open BoundedPivot (localRows phase)
open ThreeLiteralClosure (alphabet ordered in_ordered alphabet_contains)

set_option maxHeartbeats 1100000

/-- Neither polarity of a literal is paired with its opposite in a single row. -/
def Plain (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ v : Nat, (v,false) ∈ r → (v,true) ∉ r

theorem normalize_plain (f : CNF Nat) : Plain (normalize f) := by
  intro r hr v negative positive
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  have low := (in_ordered.mp negative).2
  have high := (in_ordered.mp positive).2
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have dropped : SignedPropagationSubstitution.tautology t = true := by
    apply List.any_eq_true.mpr
    exact ⟨(v,false),List.mem_dedup.mp low,by
      simpa [PropagationRepair.opposite] using List.mem_dedup.mp high⟩
  simpa [dropped] using (List.mem_filter.mp ht).2

private theorem touched (v : Nat) (r : Clause Nat) :
    PairProjection.touches (v,v) r = (r.contains (v,false) || r.contains (v,true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [PairProjection.touches, Bool.or_self, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨w,b⟩,inside,rfl⟩
    cases b
    · exact .inl inside
    · exact .inr inside
  · rintro (inside | inside)
    · exact ⟨(v,false),inside,rfl⟩
    · exact ⟨(v,true),inside,rfl⟩

/-- Signed degree counts clauses, with each clause counted once on its side. -/
def signedDegree (f : CNF Nat) (v : Nat) (b : Bool) : Nat :=
  (f.filter fun r => r.contains (v,b)).length

theorem phase_length_of_plain {f : CNF Nat} (plain : Plain f) (v : Nat) (b : Bool) :
    (phase (f,v) b).length = signedDegree f v (!b) := by
  unfold phase CNF.restrict signedDegree
  rw [List.length_map]
  change (((f.filter (PairProjection.touches (v,v))).filter
    (fun r => decide ((v,b) ∉ r))).length) = _
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r hr
  have noBoth := plain r hr v
  cases b <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [touched,Bool.and_eq_true,Bool.or_eq_true,Bool.not_false,Bool.not_true,
      List.contains_iff_mem,decide_eq_true_eq] <;> tauto

theorem local_length_of_plain {f : CNF Nat} (plain : Plain f) (v : Nat) :
    (localRows (f,v)).length = signedDegree f v false + signedDegree f v true := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have tail : Plain rs := fun c hc => plain c (List.mem_cons_of_mem _ hc)
    have count := ih tail
    have noBoth := plain r (List.mem_cons_self) v
    change ((r::rs).filter (PairProjection.touches (v,v))).length =
      signedDegree (r::rs) v false + signedDegree (r::rs) v true
    change (rs.filter (PairProjection.touches (v,v))).length = _ at count
    cases low : r.contains (v,false) <;> cases high : r.contains (v,true)
    · simpa only [signedDegree,List.filter_cons,touched,low,high,Bool.false_or,
        Bool.false_eq_true,ite_false] using count
    · simp only [signedDegree,List.filter_cons,touched,low,high,Bool.false_or,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] at count ⊢
      omega
    · simp only [signedDegree,List.filter_cons,touched,low,high,Bool.true_or,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] at count ⊢
      omega
    · exact (noBoth (List.contains_iff_mem.mp low) (List.contains_iff_mem.mp high)).elim

theorem allowed_iff_degrees {f : CNF Nat} (plain : Plain f) (v : Nat) :
    allowed (f,v) = true ↔
      signedDegree f v false ≤ 1 ∨ signedDegree f v true ≤ 1 ∨
        (signedDegree f v false = 2 ∧ signedDegree f v true = 2) := by
  rw [allowed_iff,phase_length_of_plain plain,phase_length_of_plain plain,local_length_of_plain plain]
  simpa only [Bool.not_false,Bool.not_true,Nat.mul_comm] using
    (product_le_sum_iff (signedDegree f v false) (signedDegree f v true))

theorem pick_none_iff_degrees {f : CNF Nat} (plain : Plain f) :
    pick f = none ↔ ∀ v ∈ f.distinctVars,
      2 ≤ signedDegree f v false ∧ 2 ≤ signedDegree f v true ∧
        5 ≤ signedDegree f v false + signedDegree f v true := by
  rw [pick_exact]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  rw [Bool.eq_false_iff]
  change ¬ (allowed (f,v) = true) ↔ _
  rw [allowed_iff_degrees plain]
  omega

end CanonicalResidual.NonGrowingPivot

#print axioms CanonicalResidual.NonGrowingPivot.normalize_plain
#print axioms CanonicalResidual.NonGrowingPivot.allowed_iff_degrees
#print axioms CanonicalResidual.NonGrowingPivot.pick_none_iff_degrees
