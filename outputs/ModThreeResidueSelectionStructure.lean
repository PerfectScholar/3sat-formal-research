import ModThreeResidueLayout

/-! A row with three candidate pivots prevents every disjoint readout
layout. Its chosen pivot leaves two other candidate coordinates in the
tail. The second owner of one of them cannot read the other, so its
tail overlaps the first tail without being equal to it. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection

open Peel (reads owners)
open PlanePivot (tail)

set_option maxHeartbeats 2800000
set_option maxRecDepth 18500

def choices (cs : List Nat) (r : Row) : List Nat := cs.filter (reads r)

def Valid (n : Nat) (rows : System) (js : List Nat) : Prop :=
  js ⊆ pivots n rows ∧ covered rows js = true ∧ disjoint (blockList rows js) = true

theorem pivots_nodup (n : Nat) (rows : System) : (pivots n rows).Nodup :=
  List.nodup_range.filter _

theorem tail_active {j i : Nat} {r : Row} (pivot : reads r j = true)
    (apart : i ≠ j) (used : reads r i = true) : (tail j r).getD i 0 ≠ 0 := by
  have a : ParallelPivot.scale j r ≠ 0 := by simpa [reads,ParallelPivot.scale] using pivot
  have c : r.coeffs.getD i 0 ≠ 0 := by simpa [reads] using used
  have coeff : (ParallelPivot.scaled j r).getD i 0 = ParallelPivot.scale j r * r.coeffs.getD i 0 := by
    simpa only [ParallelPivot.scaled,mul_zero] using
      (List.getD_map r.coeffs 0 (fun v => ParallelPivot.scale j r * v) (n := i))
  have preserved : (tail j r).getD i 0 = (ParallelPivot.scaled j r).getD i 0 := by
    simp only [tail,List.getD_eq_getElem?_getD,List.getElem?_set,Ne.symm apart,ite_false]
  rw [preserved,coeff]
  exact mul_ne_zero a c

theorem row_in_own_readout {n j : Nat} {rows : System} {js : List Nat} {r : Row}
    (subset : js ⊆ pivots n rows) (hj : j ∈ js) (used : r ∈ rows) (seen : reads r j = true) :
    tail j r ∈ blockList rows js := by
  have owner : r ∈ owners rows j := List.mem_filter.mpr ⟨used,seen⟩
  rw [axes_members (subset hj)] at owner
  simp only [List.mem_cons,List.not_mem_nil,or_false] at owner
  exact blockList_exact.mpr ⟨j,hj,owner.imp (congrArg (tail j)) (congrArg (tail j))⟩

private theorem other_owner_misses {n j i : Nat} {rows : System} {r : Row}
    (cand : j ∈ pivots n rows) (hr : r ∈ rows) (hj : reads r j = true)
    (hi : reads r i = true) (apart : i ≠ j) :
    ∃ s ∈ rows,reads s j = true ∧ reads s i = false := by
  have candidate_on := (List.mem_filter.mp cand).2
  have cut : separate (tail j (axes rows j).1) (tail j (axes rows j).2) = true :=
    (Bool.and_eq_true_iff.mp candidate_on).2
  have diff := separate_at cut i
  have own : r ∈ owners rows j := List.mem_filter.mpr ⟨hr,hj⟩
  rw [axes_members cand] at own
  simp only [List.mem_cons,List.not_mem_nil,or_false] at own
  obtain ⟨f,readF,g,readG⟩ := axes_owned cand
  rcases own with rfl | rfl
  · have zero := diff.resolve_left (tail_active hj apart hi)
    refine ⟨_,g,readG,Bool.eq_false_iff.mpr ?_⟩
    exact fun on => tail_active readG apart on zero
  · have zero := diff.resolve_right (tail_active hj apart hi)
    refine ⟨_,f,readF,Bool.eq_false_iff.mpr ?_⟩
    exact fun on => tail_active readF apart on zero

theorem two_unused_candidates_conflict {n : Nat} {rows : System} {js : List Nat}
    (valid : Valid n rows js) {r : Row} (hr : r ∈ rows)
    {j k l : Nat} (selected : j ∈ js) (rj : reads r j = true)
    (ck : k ∈ pivots n rows) (rk : reads r k = true) (rl : reads r l = true)
    (kj : k ≠ j) (lj : l ≠ j) (lk : l ≠ k) : False := by
  obtain ⟨s,hs,sk,notL⟩ := other_owner_misses ck hr rk rl lk
  obtain ⟨ref,_,_,unique⟩ := covered_exact valid.2.1 hr
  have noK : k ∉ js := fun h => kj ((unique k h rk).trans (unique j selected rj).symm)
  obtain ⟨p,hp,sp,_⟩ := covered_exact valid.2.1 hs
  have kp : k ≠ p := fun e => noK (e ▸ hp)
  let u := tail j r
  let v := tail p s
  have hu : u ∈ blockList rows js := row_in_own_readout valid.1 selected hr rj
  have hv : v ∈ blockList rows js := row_in_own_readout valid.1 hp hs sp
  have diff : u ≠ v := by
    intro e
    have zero : v.getD l 0 = 0 := tail_read_zero p l s (Or.inr notL)
    rw [← e] at zero
    exact tail_active rj lj rl zero
  obtain off | off := disjoint_at valid.2.2 hu hv diff k
  · exact tail_active rj kj rk off
  · exact tail_active sp kp sk off

theorem alternative_leaves_one_coordinate {n : Nat} {rows : System} {js : List Nat}
    (valid : Valid n rows js) {r : Row} (hr : r ∈ rows)
    {j k l : Nat} (selected : j ∈ js) (rj : reads r j = true)
    (cand : k ∈ pivots n rows) (rk : reads r k = true)
    (kj : k ≠ j) (lj : l ≠ j) (lk : l ≠ k) : reads r l = false := by
  cases h : reads r l with
  | false => rfl
  | true => exact (two_unused_candidates_conflict valid hr selected rj cand rk h kj lj lk).elim

theorem row_at_most_two {n : Nat} {rows : System} {js : List Nat} (valid : Valid n rows js)
    {r : Row} (hr : r ∈ rows) : (choices (pivots n rows) r).length ≤ 2 := by
  let cs := choices (pivots n rows) r
  have nd : cs.Nodup := (pivots_nodup n rows).filter _
  obtain ⟨j,hj,rj,_⟩ := covered_exact valid.2.1 hr
  have conflict {k l : Nat} (hk : k ∈ cs) (hl : l ∈ cs)
      (kj : k ≠ j) (lj : l ≠ j) (lk : l ≠ k) : False := by
    have left := List.mem_filter.mp hk
    have right := List.mem_filter.mp hl
    exact two_unused_candidates_conflict valid hr hj rj left.1 left.2 right.2 kj lj lk
  change cs.length ≤ 2
  match h : cs with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: tl =>
    have nd' : (a :: b :: c :: tl).Nodup := h ▸ nd
    have neAB : a ≠ b := fun e => (List.nodup_cons.mp nd').1 (by simp [e])
    have neAC : a ≠ c := fun e => (List.nodup_cons.mp nd').1 (by simp [e])
    have neBC : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd').2).1 (by simp [e])
    have ha : a ∈ a :: b :: c :: tl := by simp
    have hb : b ∈ a :: b :: c :: tl := by simp
    have hc : c ∈ a :: b :: c :: tl := by simp
    by_cases ja : j = a
    · subst j
      exact (conflict hb hc neAB.symm neAC.symm neBC.symm).elim
    · by_cases jb : j = b
      · subst j
        exact (conflict ha hc neAB neBC.symm neAC.symm).elim
      · exact (conflict ha hb (Ne.symm ja) (Ne.symm jb) neAB.symm).elim

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection
