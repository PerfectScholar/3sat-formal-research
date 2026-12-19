import ResidualAffineBoundarySyndromeChartFusion

/-! A guarded implication path exposes a lower bound for bounded-arity table fusion. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

set_option maxHeartbeats 1350000

def sources (m : Nat) : Finset Nat := (Finset.range (m-1)).erase 0

theorem mem_sources {m j : Nat} : j ∈ sources m ↔ 0 < j ∧ j+1 < m := by
  simp only [sources,Finset.mem_erase,Finset.mem_range]
  omega

def edges (m : Nat) (S : Finset Nat) : Finset Nat :=
  S ∪ (if 1 ∈ S then {0} else ∅) ∪ (if m-2 ∈ S then {m-1} else ∅)

theorem interior_edge {m : Nat} {S : Finset Nat} {i : Nat} (mid : i ∈ sources m) :
    i ∈ edges m S ↔ i ∈ S := by
  have hi := mem_sources.mp mid
  have nz : i ≠ 0 := by omega
  have endNe : i ≠ m-1 := by omega
  by_cases left : 1 ∈ S <;> by_cases right : m-2 ∈ S <;>
    simp [edges,left,right,nz,endNe]

theorem edge_range {m : Nat} {S : Finset Nat} (width : 3 ≤ m) (inside : S ⊆ sources m) :
    edges m S ⊆ Finset.range m := by
  intro i hi
  rcases Finset.mem_union.mp hi with first | last
  · rcases Finset.mem_union.mp first with middle | left
    · have h := mem_sources.mp (inside middle)
      exact Finset.mem_range.mpr (by omega)
    · by_cases used : 1 ∈ S
      · have eq : i = 0 := by simpa [used] using left
        exact Finset.mem_range.mpr (by omega)
      · simp [used] at left
  · by_cases used : m-2 ∈ S
    · have eq : i = m-1 := by simpa [used] using last
      exact Finset.mem_range.mpr (by omega)
    · simp [used] at last

theorem full_edges {m : Nat} (hm : 3 ≤ m) : edges m (sources m) = Finset.range m := by
  apply Finset.Subset.antisymm (edge_range hm (Finset.Subset.refl _))
  intro i hi
  have range := Finset.mem_range.mp hi
  have first : 1 ∈ sources m := mem_sources.mpr (by omega)
  have last : m-2 ∈ sources m := mem_sources.mpr (by omega)
  by_cases zero : i = 0
  · simp [edges,first,last,zero]
  · by_cases endAt : i = m-1
    · simp [edges,first,last,endAt]
    · have mid : i ∈ sources m := mem_sources.mpr (by omega)
      exact (interior_edge mid).mpr mid

def value (m : Nat) (a : Assignment) (i : Nat) : Bool :=
  if i = 0 then true else if i = m then false else a i

@[simp] theorem value_zero (m : Nat) (a : Assignment) : value m a 0 = true := by simp [value]

theorem value_end {m : Nat} (hm : 0 < m) (a : Assignment) : value m a m = false := by
  simp [value,show m ≠ 0 by omega]

def Falls (m : Nat) (a : Assignment) (i : Nat) : Prop :=
  value m a i = true ∧ value m a (i+1) = false

def Blocks (m : Nat) (S : Finset Nat) (a : Assignment) : Prop :=
  a 0 = false ∧ ∃ i ∈ edges m S, Falls m a i

theorem full_blocks {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    Blocks m (sources m) a ↔ a 0 = false := by
  refine ⟨And.left,fun guard => ⟨guard,?_⟩⟩
  rw [full_edges hm]
  by_contra absent
  have allTrue (i : Nat) (within : i ≤ m) : value m a i = true := by
    induction i with
    | zero => exact value_zero m a
    | succ i ih =>
      have before := ih (by omega)
      cases now : value m a (i+1) with
      | false => exact (absent ⟨i,Finset.mem_range.mpr (by omega),before,now⟩).elim
      | true => rfl
  have last := allTrue m le_rfl
  rw [value_end (by omega)] at last
  contradiction

def Own (es : Finset Nat) (P : Assignment → Prop) : Prop :=
  ∀ a b : Assignment, (∀ v ∈ es, a v = b v) → (P a ↔ P b)

def Essential (v : Nat) (P : Assignment → Prop) : Prop :=
  ∃ a b : Assignment, (∀ w, w ≠ v → a w = b w) ∧ P a ∧ ¬ P b

theorem essential_mem {v : Nat} {ns : Finset Nat} {P : Assignment → Prop}
    (essential : Essential v P) (reads : Own ns P) : v ∈ ns := by
  obtain ⟨a,b,same,yes,no⟩ := essential
  by_contra absent
  exact no ((reads a b (fun w hw => same w (fun eq => absent (eq ▸ hw)))).mp yes)

def threshold (h : Nat) : Assignment := fun i => i != 0 && Decidable.decide (i ≤ h)

def toggle (a : Assignment) (v : Nat) : Assignment := fun w => if w = v then !a w else a w

theorem threshold_value {m h i : Nat} (hEnd : h < m) (seen : i ≤ m) :
    value m (threshold h) i = Decidable.decide (i ≤ h) := by
  by_cases first : i = 0
  · simp [first,value]
  · by_cases last : i = m
    · simp [last,value,show m ≠ 0 by omega,show ¬m ≤ h by omega]
    · simp [value,threshold,first,last]

theorem threshold_falls {m h i : Nat} (hEnd : h < m) (seen : i < m) :
    Falls m (threshold h) i ↔ i = h := by
  simp only [Falls,threshold_value hEnd (by omega : i ≤ m),
    threshold_value hEnd (by omega : i+1 ≤ m),decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem toggle_away (m : Nat) (a : Assignment) {v i : Nat} (away : i ≠ v) :
    value m (toggle a v) i = value m a i := by
  simp [value,toggle,away]

theorem toggle_at {m v : Nat} (a : Assignment) (internal : 0 < v ∧ v < m) :
    value m (toggle a v) v = !value m a v := by
  simp [value,toggle,show v ≠ 0 by omega,show v ≠ m by omega]

private theorem threshold_clear {m h : Nat} {S : Finset Nat} (wide : 3 ≤ m)
    (valid : S ⊆ sources m) (endAt : h < m) (outside : h ∉ edges m S) :
    ¬ Blocks m S (threshold h) := by
  rintro ⟨_,i,hi,fall⟩
  have hi' := Finset.mem_range.mp (edge_range wide valid hi)
  exact outside ((threshold_falls endAt hi').mp fall ▸ hi)

theorem essential_guard {m : Nat} {S : Finset Nat}
    (valid : S ⊆ sources m) (some : S.Nonempty) : Essential 0 (Blocks m S) := by
  obtain ⟨i,hi⟩ := some
  have range := mem_sources.mp (valid hi)
  let a := threshold i
  refine ⟨a,toggle a 0,fun w ne => by simp [toggle,ne],⟨by simp [a,threshold],?_⟩,?_⟩
  · exact ⟨i,Finset.mem_union_left _ (Finset.mem_union_left _ hi),
      (threshold_falls (by omega) (by omega)).mpr rfl⟩
  · simp [Blocks,toggle,a,threshold]

private theorem essential_incoming {m v h : Nat} {S : Finset Nat}
    (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (internal : 0 < v ∧ v < m) (missing : h ∉ edges m S) (endAt : h < m)
    (yes : v-1 ∈ edges m S) (order : v ≤ h) : Essential v (Blocks m S) := by
  let a := threshold h
  refine ⟨toggle a v,a,fun w ne => by simp [toggle,ne],⟨?_,v-1,yes,?_⟩,
    threshold_clear wide valid endAt missing⟩
  · simp [toggle,a,threshold,show (0 : Nat) ≠ v by omega]
  · have pred : v - 1 + 1 = v := by omega
    have before : value m a (v-1) = true := by
      change value m (threshold h) (v-1) = true
      rw [threshold_value endAt (by omega),decide_eq_true_eq]
      omega
    have atV : value m a v = true := by
      change value m (threshold h) v = true
      rw [threshold_value endAt (by omega),decide_eq_true_eq]
      exact order
    exact ⟨(toggle_away _ _ (by omega)).trans before,
      pred.symm ▸ ((toggle_at _ internal).trans (by simp [atV]))⟩

private theorem essential_outgoing {m v h : Nat} {S : Finset Nat}
    (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (internal : 0 < v ∧ v < m) (missing : h ∉ edges m S) (endAt : h < m)
    (yes : v ∈ edges m S) (order : h < v) : Essential v (Blocks m S) := by
  let a := threshold h
  refine ⟨toggle a v,a,fun w ne => by simp [toggle,ne],⟨?_,v,yes,?_⟩,
    threshold_clear wide valid endAt missing⟩
  · simp [toggle,a,threshold,show (0 : Nat) ≠ v by omega]
  · have after : value m a (v+1) = false := by
      change value m (threshold h) (v+1) = false
      rw [threshold_value endAt (by omega),decide_eq_false_iff_not]
      omega
    have atV : value m a v = false := by
      change value m (threshold h) v = false
      rw [threshold_value endAt (by omega),decide_eq_false_iff_not]
      omega
    exact ⟨(toggle_at _ internal).trans (by simp [atV]),
      (toggle_away _ _ (by omega)).trans after⟩

theorem essential_incident {m v : Nat} {S : Finset Nat}
    (wide : 3 ≤ m) (valid : S ⊆ sources m) (proper : S ≠ sources m)
    (internal : 0 < v ∧ v < m) (incident : v-1 ∈ edges m S ∨ v ∈ edges m S) :
    Essential v (Blocks m S) := by
  have omitted : ∃ h ∈ sources m, h ∉ S := by
    by_contra none
    exact proper (Finset.Subset.antisymm valid (fun h hh => by
      by_contra absent
      exact none ⟨h,hh,absent⟩))
  obtain ⟨h,hh,noH⟩ := omitted
  have endAt : h < m := by have := mem_sources.mp hh; omega
  have missing := fun yes => noH ((interior_edge hh).mp yes)
  by_cases l : v-1 ∈ edges m S
  · by_cases starts : v ≤ h
    · exact essential_incoming wide valid internal missing endAt l starts
    · by_cases r : v ∈ edges m S
      · exact essential_outgoing wide valid internal missing endAt r (by omega)
      · exact essential_incoming wide valid internal r internal.2 l le_rfl
  · exact essential_outgoing wide valid internal l (by omega) (incident.resolve_left l) (by omega)

def affected (S : Finset Nat) : Finset Nat := insert 0 (S ∪ S.image (·+1))

theorem affected_essential {m : Nat} {S : Finset Nat} (wide : 3 ≤ m)
    (valid : S ⊆ sources m) (proper : S ≠ sources m) (some : S.Nonempty) :
    ∀ v ∈ affected S, Essential v (Blocks m S) := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | rest
  · exact essential_guard valid some
  · rcases Finset.mem_union.mp rest with l | r
    · have b := mem_sources.mp (valid l)
      exact essential_incident wide valid proper (by omega) (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ l)))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp r
      have b := mem_sources.mp (valid hj)
      have e : j+1-1 ∈ edges m S := by
        have live := Finset.mem_union_left (if m-2 ∈ S then {m-1} else ∅)
          (Finset.mem_union_left (if 1 ∈ S then {0} else ∅) hj)
        simpa only [edges,Nat.add_sub_cancel] using live
      exact essential_incident wide valid proper (by omega) (Or.inl e)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
