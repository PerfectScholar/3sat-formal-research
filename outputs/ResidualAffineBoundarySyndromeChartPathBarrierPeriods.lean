import ResidualAffineBoundarySyndromeChartPathBarrierBounds

/-! Proper path unions have no translation on any genuinely observed coordinate. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1600000

def Period (P : Assignment → Prop) (d : Assignment) : Prop := ∀ a, P a ↔ P (translate a d)

def Legal (m : Nat) (S : Finset Nat) (a : Assignment) : Prop :=
  ∀ j ∈ edges m S, ¬ Falls m a j

private theorem threshold_legal {m h : Nat} {S : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (low : h < m) (missing : h ∉ edges m S) : Legal m S (threshold h) := by
  intro i hi no
  exact missing ((threshold_falls low (Finset.mem_range.mp (edge_range wide valid hi))).mp no ▸ hi)

private theorem prefix_on {m : Nat} {S : Finset Nat} {a : Assignment} (law : Legal m S a) (k : Nat)
    (kept : ∀ i < k, i ∈ edges m S) : value m a k = true := by
  induction k with
  | zero => exact value_zero ..
  | succ k ih =>
    have earlier := ih fun i hi => kept i (by omega)
    apply Bool.eq_true_of_not_eq_false
    exact fun off => law k (kept k (by omega)) ⟨earlier,off⟩

private theorem suffix_off {m : Nat} {S : Finset Nat} {a : Assignment} (wide : 3 ≤ m)
    (law : Legal m S a) (k : Nat) (within : k ≤ m) (kept : ∀ j, k ≤ j → j < m → j ∈ edges m S) :
    value m a k = false := by
  by_cases last : k = m
  · subst k
    exact value_end (by omega) _
  · have next := suffix_off wide law (k+1) (by omega) (fun j h hj => kept j (by omega) hj)
    apply Bool.eq_false_iff.mpr
    exact fun on => law k (kept k le_rfl (by omega)) ⟨on,next⟩
termination_by m-k
decreasing_by omega

private theorem d_zero_of_fixed {a d : Assignment} {j : Nat} (same : translate a d j = a j) : d j = false := by
  change (a j ^^ d j) = a j at same
  cases ha : a j <;> cases hd : d j <;> simp_all

private theorem fixed_internal {m : Nat} {a d : Assignment} {j : Nat} (lo : 0 < j) (hi : j < m)
    (same : value m (translate a d) j = value m a j) : d j = false := by
  apply d_zero_of_fixed (a := a)
  simpa only [value,ite_eq_right (show j ≠ 0 by omega),ite_eq_right (show j ≠ m by omega)] using same

theorem period_guard {m : Nat} {S : Finset Nat} {d : Assignment} (valid : S ⊆ sources m)
    (some : S.Nonempty) (stable : Period (Blocks m S) d) : d 0 = false := by
  obtain ⟨i,hi⟩ := some
  have scope := mem_sources.mp (valid hi)
  let a := threshold i
  have denied : Blocks m S a := ⟨by simp [a,threshold],i,Finset.mem_union_left _ (Finset.mem_union_left _ hi),
    (threshold_falls (by omega) (by omega)).mpr rfl⟩
  simpa [a,threshold,FlipNormalization.xor] using ((stable a).mp denied).1

private theorem legal_translate {m : Nat} {S : Finset Nat} {a d : Assignment}
    (stable : Period (Blocks m S) d) (guard : d 0 = false) (initial : a 0 = false) (law : Legal m S a) :
    Legal m S (translate a d) := by
  intro i hi bad
  have denied : Blocks m S (translate a d) := ⟨by simp [FlipNormalization.xor,initial,guard],i,hi,bad⟩
  obtain ⟨_,j,hj,fall⟩ := (stable a).mpr denied
  exact law j hj fall

def twoRuns (lo pivot hi : Nat) : Assignment :=
  fun j => j != 0 && Decidable.decide (j ≤ lo ∨ pivot < j ∧ j ≤ hi)

private theorem twoRuns_value {m lo pivot hi j : Nat} (last : hi < m) (below : lo < hi) :
    value m (twoRuns lo pivot hi) j = Decidable.decide (j ≤ lo ∨ pivot < j ∧ j ≤ hi) := by
  by_cases first : j = 0
  · simp [first,value]
  · by_cases endAt : j = m
    · have off : ¬ (m ≤ lo ∨ pivot < m ∧ m ≤ hi) := by omega
      simp [endAt,value,show m ≠ 0 by omega,off]
    · simp [twoRuns,value,first,endAt]

private theorem twoRuns_legal {m lo i hi : Nat} {S : Finset Nat}
    (loEdge : lo ∉ edges m S) (hiEdge : hi ∉ edges m S) (left : lo < i) (right : i < hi) (last : hi < m) :
    Legal m S (twoRuns lo i hi) := by
  intro j picked no
  simp only [Falls,twoRuns_value last (by omega : lo < hi),decide_eq_true_eq,decide_eq_false_iff_not] at no
  have atEnd : j = lo ∨ j = hi := by omega
  rcases atEnd with rfl | rfl
  · exact loEdge picked
  · exact hiEdge picked

private theorem some_omitted {m : Nat} {S : Finset Nat} (valid : S ⊆ sources m) (proper : S ≠ sources m) :
    ∃ j, j < m ∧ j ∉ edges m S := by
  have found : ∃ j ∈ sources m, j ∉ S := by
    by_contra none
    exact proper (Finset.Subset.antisymm valid (fun j hj => by
      by_contra absent
      exact none ⟨j,hj,absent⟩))
  obtain ⟨j,used,absent⟩ := found
  exact ⟨j,by have := mem_sources.mp used; omega,fun yes => absent ((interior_edge used).mp yes)⟩

theorem period_fixes_pair {m i : Nat} {S : Finset Nat} {d : Assignment} (wide : 3 ≤ m)
    (valid : S ⊆ sources m) (proper : S ≠ sources m) (picked : i ∈ S)
    (stable : Period (Blocks m S) d) : d i = false ∧ d (i+1) = false := by
  have interior := mem_sources.mp (valid picked)
  have on : i ∈ edges m S := Finset.mem_union_left _ (Finset.mem_union_left _ picked)
  have guard := period_guard valid ⟨i,picked⟩ stable
  have shiftLegal {a : Assignment} (ha : a 0 = false) (law : Legal m S a) : Legal m S (translate a d) :=
    legal_translate stable guard ha law
  obtain ⟨h,hEnd,absent⟩ := some_omitted valid proper
  have source := threshold_legal wide valid hEnd absent
  have moved := shiftLegal (by simp [threshold] : threshold h 0 = false) source
  by_cases before : ∃ lo, lo < i ∧ lo ∉ edges m S
  · by_cases after : ∃ hi, i < hi ∧ hi < m ∧ hi ∉ edges m S
    · obtain ⟨lo,left,noL⟩ := before
      obtain ⟨hi,right,last,noR⟩ := after
      have test (a : Assignment) (guard : a 0 = false) (law : Legal m S a) :
          ¬ ((a i ^^ d i) = true ∧ (a (i+1) ^^ d (i+1)) = false) := by
        have impossible := shiftLegal guard law i on
        simpa [Falls,value,show i ≠ 0 by omega,show i ≠ m by omega,show i+1 ≠ m by omega,
          FlipNormalization.xor] using impossible
      cases x : d i <;> cases y : d (i+1)
      · exact ⟨rfl,rfl⟩
      · have h := test (threshold hi) (by simp [threshold]) (threshold_legal wide valid last noR)
        exact (h (by simp [threshold,x,y,show i ≠ 0 by omega,show i ≤ hi by omega,show i+1 ≤ hi by omega])).elim
      · have h := test (threshold lo) (by simp [threshold]) (threshold_legal wide valid (by omega) noL)
        exact (h (by simp [threshold,x,y,show ¬i ≤ lo by omega,show ¬i+1 ≤ lo by omega])).elim
      · have h := test (twoRuns lo i hi) (by simp [twoRuns]) (twoRuns_legal noL noR left right last)
        exact (h (by simp [twoRuns,x,y,show i+1 ≤ hi by omega,show ¬i ≤ lo by omega,
          show ¬i+1 ≤ lo by omega])).elim
    · have fixed : ∀ j, i ≤ j → j < m → j ∈ edges m S := by
        intro j earlier within
        by_cases same : i = j
        · exact same ▸ on
        · by_contra miss
          exact after ⟨j,by omega,within,miss⟩
      exact ⟨fixed_internal (by omega) (by omega)
        ((suffix_off wide moved i (by omega) fixed).trans (suffix_off wide source i (by omega) fixed).symm),
        fixed_internal (by omega) (by omega)
        ((suffix_off wide moved (i+1) (by omega) (fun j hj => fixed j (by omega))).trans
          (suffix_off wide source (i+1) (by omega) (fun j hj => fixed j (by omega))).symm)⟩
  · have fixed : ∀ j < i+1, j ∈ edges m S := by
      intro j earlier
      by_cases same : i = j
      · exact same ▸ on
      · by_contra miss
        exact before ⟨j,by omega,miss⟩
    exact ⟨fixed_internal (by omega) (by omega)
      ((prefix_on moved i (fun j hj => fixed j (by omega))).trans
        (prefix_on source i (fun j hj => fixed j (by omega))).symm),
      fixed_internal (by omega) (by omega)
      ((prefix_on moved (i+1) fixed).trans (prefix_on source (i+1) fixed).symm)⟩

theorem exact_periods {m : Nat} {S : Finset Nat} (wide : 3 ≤ m)
    (valid : S ⊆ sources m) (proper : S ≠ sources m) (some : S.Nonempty) (d : Assignment) :
    Period (Blocks m S) d ↔ ∀ j ∈ affected S, d j = false := by
  constructor
  · intro stable j hj
    rcases Finset.mem_insert.mp hj with rfl | more
    · exact period_guard valid some stable
    · rcases Finset.mem_union.mp more with first | next
      · exact (period_fixes_pair wide valid proper first stable).1
      · obtain ⟨i,used,rfl⟩ := Finset.mem_image.mp next
        exact (period_fixes_pair wide valid proper used stable).2
  · intro fixed a
    apply affected_sufficient wide valid
    intro j hj
    simp [FlipNormalization.xor,fixed j hj]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
