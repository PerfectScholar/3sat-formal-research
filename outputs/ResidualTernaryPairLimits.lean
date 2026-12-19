import ResidualTernaryPairEvidence

/-! Corroboration is presentation invariant and can grow without forcing any phase. -/
namespace CanonicalResidual.TernaryPairEvidence

open Cslib.Logic.PL
open ParityReach (Edge Mark)

theorem rowWitness_perm {r s : Clause Nat} (same : r.Perm s) (w : Witness) :
    w ∈ rowWitnesses r ↔ w ∈ rowWitnesses s := by
  rw [rowWitness_iff,rowWitness_iff,same.length_eq]
  simp only [same.mem_iff]

theorem evidence_reorder {f g : CNF Nat}
    (forth : ∀ r ∈ f, ∃ s ∈ g, r.Perm s)
    (back : ∀ s ∈ g, ∃ r ∈ f, s.Perm r) (e : Edge) :
    e ∈ evidence f ↔ e ∈ evidence g := by
  have move (x y : CNF Nat) (rel : ∀ r ∈ x, ∃ s ∈ y, r.Perm s) (w : Witness)
      (used : w ∈ witnesses x) : w ∈ witnesses y := by
    obtain ⟨r,hr,hit⟩ := (witnesses_iff ..).mp used
    obtain ⟨s,hs,same⟩ := rel r hr
    exact (witnesses_iff ..).mpr ⟨s,hs,(rowWitness_perm same w).mp hit⟩
  have same (w : Witness) : w ∈ witnesses f ↔ w ∈ witnesses g :=
    ⟨move f g forth w,move g f back w⟩
  obtain ⟨u,v,b⟩ := e
  simp only [edge_iff,same]

def parallel (n : Nat) (s t : Bool) : CNF Nat :=
  (List.range n).map fun i => [(0,s),(1,t),(i+2,true)]

theorem parallel_has_witness (n : Nat) (s t : Bool) (i : Nat) (hi : i < n) :
    ((0,1,s ^^ t),i+2) ∈ witnesses (parallel n s t) := by
  apply (witnesses_iff ..).mpr
  refine ⟨[(0,s),(1,t),(i+2,true)],List.mem_map_of_mem (List.mem_range.mpr hi),?_⟩
  apply (rowWitness_iff ..).mpr
  refine ⟨rfl,(0,s),by simp,(1,t),by simp,(i+2,true),by simp,?_,?_,?_,rfl⟩
  · change (0 : Nat) ≠ 1
    decide
  · change (0 : Nat) ≠ i+2
    omega
  · change (1 : Nat) ≠ i+2
    omega

theorem parallel_witness_bit {n v : Nat} {s t b : Bool}
    (used : ((0,1,b),v) ∈ witnesses (parallel n s t)) : b = (s ^^ t) := by
  obtain ⟨row,hr,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨_,a,ha,c,hc,_,_,_,_,_,eq⟩ := (rowWitness_iff ..).mp hit
  have zero : a.1 = 0 := (congrArg (fun w : Witness => w.1.1) eq).symm
  have one : c.1 = 1 := (congrArg (fun w : Witness => w.1.2.1) eq).symm
  have first : a.2 = s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · contradiction
    · simp at zero
  have second : c.2 = t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · contradiction
    · rfl
    · have bad : i+2 = 1 := one
      omega
  have sign : b = (a.2 ^^ c.2) := congrArg (fun w : Witness => w.1.2.2) eq
  rw [first,second] at sign
  exact sign

theorem parallel_agreed {n : Nat} (large : 2 ≤ n) (s t : Bool) :
    (0,1,s ^^ t) ∈ evidence (parallel n s t) := by
  apply (edge_iff ..).mpr
  refine ⟨⟨2,3,by decide,parallel_has_witness n s t 0 (by omega),
    parallel_has_witness n s t 1 (by omega)⟩,?_⟩
  intro v bad
  have no (b : Bool) : (!b) ≠ b := by cases b <;> decide
  exact no _ (parallel_witness_bit bad)

theorem parallel_extends (n : Nat) (s t x y : Bool) :
    ∃ a : Nat → Bool, (parallel n s t).eval a = true ∧ a 0 = x ∧ a 1 = y := by
  let a (v : Nat) := if v = 0 then x else if v = 1 then y else true
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,by simp [a],by simp [a]⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  have one : i+2 ≠ 1 := by omega
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(i+2,true),by simp,by simp [a,one]⟩

theorem parallel_opposite_model (n : Nat) (s t : Bool) :
    ∃ a : Nat → Bool, (parallel n s t).eval a = true ∧ (a 0 ^^ a 1) = !(s ^^ t) := by
  obtain ⟨a,hz,hx,hy⟩ := parallel_extends n s t false (!(s ^^ t))
  exact ⟨a,hz,by simp [hx,hy]⟩

end CanonicalResidual.TernaryPairEvidence

#print axioms CanonicalResidual.TernaryPairEvidence.evidence_reorder
#print axioms CanonicalResidual.TernaryPairEvidence.parallel_agreed
#print axioms CanonicalResidual.TernaryPairEvidence.parallel_extends
