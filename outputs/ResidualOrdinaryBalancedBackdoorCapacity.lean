import ResidualOrdinaryBalancedBackdoor

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
  (Names Scopes Cover supports attempt narrow search_sound)

set_option maxRecDepth 22500
set_option maxHeartbeats 6500000

def incidence (scopes : Scopes) (v : Nat) : Nat :=
  scopes.countP (fun row => row.contains v)

/-- A degree cap on distinct remaining ternary supports gives a lower bound
    on the size of every strong backdoor formed by hitting those supports. -/
theorem cover_occurrence_lower {scopes : Scopes} {xs : Names} {degree : Nat}
    (hit : Cover scopes xs) (few : ∀ v ∈ xs,incidence scopes v ≤ degree) :
    scopes.length ≤ degree * xs.length := by
  have count (rows : Scopes) (covers : Cover rows xs) :
      rows.length ≤ (xs.map (incidence rows)).sum := by
    induction rows with
    | nil => exact Nat.zero_le _
    | cons row rest ih =>
      obtain ⟨v,inRow,inXs⟩ := covers row List.mem_cons_self
      have tail := ih (fun r seen => covers r (List.mem_cons_of_mem _ seen))
      have one : 1 ≤ (xs.map (fun x => if row.contains x then 1 else 0)).sum := by
        have seen : 1 ∈ xs.map (fun x => if row.contains x then 1 else 0) :=
          List.mem_map.mpr ⟨v,inXs,by simp [inRow]⟩
        exact List.le_sum_of_mem seen
      have step (x : Nat) : incidence (row::rest) x =
          (if row.contains x then 1 else 0) + incidence rest x := by
        simp only [incidence,List.countP_cons,Nat.add_comm]
      rw [List.map_congr_left (fun x _ => step x),List.sum_map_add]
      simp only [List.length_cons]
      omega
  refine (count scopes hit).trans ?_
  calc
    _ ≤ (xs.map (fun _ => degree)).sum := List.sum_le_sum few
    _ = degree * xs.length := by simp [Nat.mul_comm]

theorem leaf_refuses_by_degree {f : Formula} {degree : Nat}
    (few : ∀ v, incidence (supports f) v ≤ degree)
    (large : degree * CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget f
      < (supports f).length) : leaf (packet f) = none := by
  let limit := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget f
  show attempt f = none
  by_cases valid : narrow f = true
  · cases h : CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.choose f with
    | none => simp [attempt,valid,h]
    | some xs =>
      have found : CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.search
          (supports f) limit = some xs := h
      obtain ⟨hit,cap⟩ := search_sound found
      have lower := cover_occurrence_lower hit (fun v _ => few v)
      have total := lower.trans (Nat.mul_le_mul_left degree cap)
      exact (Nat.not_le_of_lt large total).elim
  · simp [attempt,valid]

theorem incidence_zero_of_absent {f : Formula} {v : Nat} (absent : v ∉ f.distinctVars) :
    incidence (supports f) v = 0 := by
  unfold incidence
  rw [List.countP_eq_length_filter]
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro span used
  obtain ⟨member,hit⟩ := List.mem_filter.mp used
  obtain ⟨r,hr,_,eq⟩ := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.supports_mem.mp member
  have atRow : v ∈ r.map Prod.fst := eq.symm ▸ List.contains_iff_mem.mp hit
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp atRow
  exact absent (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,l.eta ▸ hl⟩))

#print axioms cover_occurrence_lower
#print axioms leaf_refuses_by_degree
#print axioms incidence_zero_of_absent

end CanonicalResidual.OrdinaryBalancedBackdoor
