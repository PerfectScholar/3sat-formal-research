import ResidualPairProjection

/-! On ternary input every local pair phase is a binary CNF. -/
namespace CanonicalResidual.PairProjection

open Cslib.Logic.PL

theorem local_phase_binary (p : Input) (x y : Bool)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) : ∀ r ∈ phase p x y, r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,hs,_,trimLast⟩ := CNF.mem_restrict.mp hr
  obtain ⟨t,ht,_,trimFirst⟩ := CNF.mem_restrict.mp hs
  have one : s.Sublist t := by rw [← trimFirst]; exact List.filter_sublist
  have two : r.Sublist s := by rw [← trimLast]; exact List.filter_sublist
  have weights := wide t (List.mem_filter.mp ht).1
  have used := (List.mem_filter.mp ht).2
  obtain ⟨l,hl,endpoint⟩ := List.any_eq_true.mp used
  have distinct : r ≠ t := by
    intro equal
    have found : l ∈ r := by rw [equal]; exact hl
    simp only [Bool.or_eq_true,beq_iff_eq] at endpoint
    rcases endpoint with left | right
    · have carries : l.1 ∈ ((localRows p).restrict p.2.1 x).vars :=
        CNF.mem_vars.mpr ⟨s,hs,l.2,two.subset found⟩
      rw [left] at carries
      exact CNF.notMem_vars_restrict (localRows p) p.2.1 x carries
    · have carries : l.1 ∈ (phase p x y).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,found⟩
      rw [right] at carries
      exact CNF.notMem_vars_restrict ((localRows p).restrict p.2.1 x) p.2.2 y carries
  have bounded := two.trans one
  have strict := bounded.length_le.lt_of_ne (fun eq => distinct (bounded.eq_of_length eq))
  omega

end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.local_phase_binary
