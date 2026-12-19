import ResidualSettledCirculantClosure

namespace CanonicalResidual.SettledCutBarriers

open Cslib.Logic.PL
open OrdinaryBalancedBackdoor (leaf packet incidence leaf_refuses_by_degree)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
  (supports supports_mem budget)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem root_rows_count (n : Nat) : (circulant n).length = 2*n := by
  have keep : (List.range n).filter (keeps n []) = List.range n := by
    apply List.filter_eq_self.mpr
    intro i _
    exact keeps_iff.mpr (fun _ _ => by simp)
  simp [circulant,cofactor,keep,Nat.two_mul]

private theorem root_support_mem {n : Nat} {r : List Nat} :
    r ∈ supports (circulant n) ↔ r ∈ (List.range n).map (span n) := by
  have trimmed (i : Nat) : trim n [] i = span n i := by simp [trim]
  have signed_names (b : Bool) (xs : List Nat) : (signed b xs).map Prod.fst = xs := by
    simp [signed,List.map_map,Function.comp_def]
  rw [supports_mem,List.mem_map]
  constructor
  · rintro ⟨c,listed,width,eq⟩
    rcases cofactor_rows listed with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
    · exact ⟨i,List.mem_range.mpr hi,(trimmed i).symm.trans ((signed_names true _).symm.trans eq)⟩
    · exact ⟨i,List.mem_range.mpr hi,(signed_names false _).symm.trans eq⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨signed true (trim n [] i),positive_row (List.mem_range.mp hi),?_,?_⟩
    · simp [trimmed,signed,span,offsets_length]
    · rw [signed_names,trimmed]

private theorem root_supports_count {n : Nat} (wide : 6 < n) : (supports (circulant n)).length = n := by
  have unique : ((List.range n).map (span n)).Nodup := by
    apply List.nodup_range.map_on
    intro i hi j hj eq
    have left := List.mem_range.mp hi
    have right := List.mem_range.mp hj
    have pos : (i+1)%n ∈ span n i := mem_span.mpr ⟨1,by decide,rfl⟩
    have diff : i ≠ (i+1)%n := by
      by_cases h : i+1<n
      · rw [Nat.mod_eq_of_lt h]; omega
      · have zero : (i+1)%n = 0 := by rw [show i+1=n by omega,Nat.mod_self]
        rw [zero]; omega
    exact spans_linear wide left right diff (span_seed left) (eq ▸ span_seed left) pos (eq ▸ pos)
  have nd : (supports (circulant n)).Nodup := List.nodup_dedup _
  have size := le_antisymm
    (nd.length_le_of_subset (fun _ => root_support_mem.mp))
    (unique.length_le_of_subset (fun _ => root_support_mem.mpr))
  simpa only [List.length_map,List.length_range] using size

private theorem root_support_degree {n : Nat} (wide : 6 < n) (v : Nat) :
    incidence (supports (circulant n)) v ≤ 3 := by
  by_cases live : v < n
  · unfold incidence
    rw [List.countP_eq_length_filter]
    have nd : ((supports (circulant n)).filter (·.contains v)).Nodup :=
      (List.nodup_dedup _).filter _
    have sub : ((supports (circulant n)).filter (·.contains v)) ⊆
        (incidenceRows n v).map (span n) := by
      intro spanRow entry
      obtain ⟨member,test⟩ := List.mem_filter.mp entry
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (root_support_mem.mp member)
      exact List.mem_map_of_mem (incidenceRows_mem.mpr ⟨List.mem_range.mp hi,List.contains_iff_mem.mp test⟩)
    have le := nd.length_le_of_subset sub
    rwa [List.length_map,incidenceRows_three wide live] at le
  · rw [OrdinaryBalancedBackdoor.incidence_zero_of_absent (f := circulant n) (by
      simpa [circulant,cofactor_vars] using live)]
    decide

private theorem exponent_dominates (k : Nat) (large : 5 ≤ k) : 3*k < 2^(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases base : k < 5
    · have h : k = 4 := by omega
      subst k
      decide
    · have prev := ih (by omega)
      have step : 2^k = 2^(k-1)*2 := by
        conv_lhs => rw [show k = (k-1)+1 by omega]
        rw [Nat.pow_succ]
      change 3*(k+1) < 2^k
      have pos : 1 ≤ 2^(k-1) := Nat.one_le_pow _ _ (by decide)
      rw [step]
      omega

theorem root_leaf_none {n : Nat} (large : 14 ≤ n) : leaf (packet (circulant n)) = none := by
  have wide : 6 < n := by omega
  apply leaf_refuses_by_degree (degree := 3) (root_support_degree wide)
  rw [root_supports_count wide,budget,root_rows_count]
  let k := Nat.log 2 (2*n+1)
  change 3*k < n
  by_cases small : k < 5
  · omega
  · have lower := exponent_dominates k (by omega)
    have bound : 2^k ≤ 2*n+1 := Nat.pow_log_le_self 2 (by omega)
    have eq : 2^k = 2^(k-1)*2 := by
      conv_lhs => rw [show k = (k-1)+1 by omega]
      rw [Nat.pow_succ]
    rw [eq] at bound
    omega

#print axioms root_leaf_none

end CanonicalResidual.SettledCutBarriers
