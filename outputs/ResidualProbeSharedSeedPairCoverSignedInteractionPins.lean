import ResidualProbeSharedSeedPairCoverSignedInteractionBitTime
import ResidualProbeSharedSeedPairCoverComplementSeparatorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins

open TwoPortPrices (Prices atMask)
open SignedInteraction
open FactoredRewrite.Partial.Closure
open scoped BigOperators

def freeRows (rows : List Term) (xs : List Nat) : List Term :=
  rows.filter fun r => !xs.contains r.1.1 && !xs.contains r.1.2

theorem free_rows_mem {rows : List Term} {xs : List Nat} {r : Term} :
    r ∈ freeRows rows xs ↔ r ∈ rows ∧ r.1.1 ∉ xs ∧ r.1.2 ∉ xs := by
  simp [freeRows,Bool.and_eq_true]

def pinBit (xs on : List Nat) (v : Nat) (b : Bool) : Bool := if xs.contains v then on.contains v else b

def pinned (xs on : List Nat) (r : Term) : Term :=
  let l := pinBit xs on r.1.1
  let t := pinBit xs on r.1.2
  (r.1,(atMask r.2 (l false) (t false),atMask r.2 (l true) (t false),
    atMask r.2 (l false) (t true),atMask r.2 (l true) (t true)))

theorem pinned_value (xs on : List Nat) (r : Term) (a b : Bool) :
    atMask (pinned xs on r).2 a b = atMask r.2 (pinBit xs on r.1.1 a) (pinBit xs on r.1.2 b) := by
  cases a <;> cases b <;> rfl

theorem untouched_unchanged (xs on : List Nat) (r : Term) (a : r.1.1 ∉ xs) (b : r.1.2 ∉ xs) :
    pinned xs on r = r := by
  obtain ⟨⟨u,v⟩,x,y,z,w⟩ := r
  simp [pinned,pinBit,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,a,b]

theorem touched_is_neutral (xs on : List Nat) (r : Term) (uses : r.1.1 ∈ xs ∨ r.1.2 ∈ xs) :
    diagonal (pinned xs on r).2 = offDiagonal (pinned xs on r).2 := by
  rcases uses with left | right
  · by_cases right : r.1.2 ∈ xs <;>
      simp [pinned,pinBit,diagonal,offDiagonal,Prices.empty,Prices.left,Prices.right,Prices.both,left,right]
  · by_cases left : r.1.1 ∈ xs
    · simp [pinned,pinBit,diagonal,offDiagonal,Prices.empty,Prices.left,Prices.right,Prices.both,left,right]
    · simp [pinned,pinBit,diagonal,offDiagonal,Prices.empty,Prices.left,Prices.right,Prices.both,left,right,Nat.add_comm]

theorem pinned_compatible {rows : List Term} {xs : List Nat} {flip : Assignment}
    (ready : Compatible (freeRows rows xs) flip) (on : List Nat) :
    ∀ r ∈ (rows.map (conditioned flip)).map (pinned xs on), r.1.1 = r.1.2 ∨ Submodular r.2 := by
  intro r seen
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hp
  by_cases any : old.1.1 ∈ xs ∨ old.1.2 ∈ xs
  · exact .inr (touched_is_neutral xs on (conditioned flip old) any).le
  · have left : old.1.1 ∉ xs := fun h => any (.inl h)
    have right : old.1.2 ∉ xs := fun h => any (.inr h)
    rw [untouched_unchanged xs on (conditioned flip old) left right]
    exact ready old (free_rows_mem.mpr ⟨used,left,right⟩)

def pinAssignment (xs on : List Nat) (a : Assignment) : Assignment := fun v => pinBit xs on v (a v)

theorem pin_preserves_score (rows : List Term) (xs on : List Nat) (a : Assignment) :
    score (rows.map (pinned xs on)) a = score rows (pinAssignment xs on a) := by
  simp only [score,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact pinned_value xs on r (a r.1.1) (a r.1.2)

theorem masks_complete {cap : Nat} {xs : List Nat} (fit : xs.length ≤ cap) (a : Assignment) :
    ∃ on ∈ Pendant.alternatives cap xs, pinAssignment xs on a = a := by
  let selected := xs.filter a
  refine ⟨selected,?_,?_⟩
  · rw [Pendant.alternatives_complete fit]
    exact List.mem_sublists'.mpr List.filter_sublist
  · funext v
    by_cases h : v ∈ xs
    · have member : selected.contains v = a v := by
        apply Bool.eq_iff_iff.mpr
        simp [selected,h]
      change (if xs.contains v then selected.contains v else a v) = a v
      rw [ite_eq_left (List.contains_iff_mem.mpr h),member]
    · simp [pinAssignment,pinBit,h]

theorem mask_count {cap : Nat} {xs : List Nat} (fit : xs.length ≤ cap) :
    (Pendant.alternatives cap xs).length = 2^xs.length := by
  rw [Pendant.alternatives_complete fit,List.length_sublists']

def candidates (cap : Nat) (rows : List Term) : List (List Nat) :=
  []::ComplementSeparator.cuts cap (names rows)

theorem candidates_exact {cap : Nat} {rows : List Term} {xs : List Nat} :
    xs ∈ candidates cap rows ↔ xs.length ≤ cap ∧ xs ⊆ names rows ∧ xs.Pairwise (· < ·) := by
  rw [candidates,List.mem_cons,ComplementSeparator.mem_cuts]
  constructor
  · rintro (rfl | ⟨_,fit,live,sorted⟩)
    · simp
    · exact ⟨fit,live,sorted⟩
  · rintro ⟨fit,live,sorted⟩
    cases xs with
    | nil => exact .inl rfl
    | cons x tail => exact .inr ⟨by simp,fit,live,sorted⟩

theorem candidate_count (cap : Nat) (rows : List Term) :
    (candidates cap rows).length = 1+∑ i ∈ Finset.range cap, (names rows).length.choose (i+1) := by
  have unique : (names rows).Nodup := List.nodup_dedup _
  simp [candidates,ComplementSeparator.cuts_count unique,Nat.add_comm]

abbrev Plan := List Nat × List Nat

def offer (rows : List Term) (xs : List Nat) : Option Plan :=
  (findFrame (freeRows rows xs)).map fun flip => (xs,flip)

def locate (cap : Nat) (rows : List Term) : Option Plan := (candidates cap rows).findSome? (offer rows)

theorem locate_sound {cap : Nat} {rows : List Term} {p : Plan} (answer : locate cap rows = some p) :
    p.1.length ≤ cap ∧ Compatible (freeRows rows p.1) p.2.contains := by
  obtain ⟨xs,considered,found⟩ := List.exists_of_findSome?_eq_some answer
  obtain ⟨flip,ready,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨(candidates_exact.mp considered).1,frame_found ready⟩

theorem locate_missing (cap : Nat) (rows : List Term) :
    locate cap rows = none ↔ ¬ ∃ xs ∈ candidates cap rows, ∃ a, Compatible (freeRows rows xs) a := by
  have no (xs : List Nat) : offer rows xs = none ↔ ¬ ∃ a, Compatible (freeRows rows xs) a := by
    rw [← frame_missing]
    cases h : findFrame (freeRows rows xs) <;> simp [offer,h]
  simp only [locate,List.findSome?_eq_none_iff,no,not_exists,not_and]

def scanMasks (cap : Nat) (q : Query) (xs : List Nat) : Bool :=
  (Pendant.alternatives cap xs).any fun on => decidePrepared (q.1.map (pinned xs on),q.2)

theorem scan_masks_exact {cap : Nat} {q : Query} {xs : List Nat} {flip : Assignment}
    (fit : xs.length ≤ cap) (ready : Compatible (freeRows q.1 xs) flip) :
    scanMasks cap (q.1.map (conditioned flip),q.2) xs = true ↔ within q.1 q.2 := by
  have branch (on : List Nat) :
      decidePrepared (((q.1.map (conditioned flip)).map (pinned xs on)),q.2) = true ↔
        ∃ a, score q.1 (switch flip (pinAssignment xs on a)) ≤ q.2 := by
    have good := pinned_compatible ready on
    have cut := minimum_cut_threshold ((q.1.map (conditioned flip)).map (pinned xs on)) q.2 good
    constructor
    · intro yes
      obtain ⟨a,fit⟩ := cut.mp (of_decide_eq_true yes)
      exact ⟨a,by simpa only [pin_preserves_score,conditioned_score] using fit⟩
    · rintro ⟨a,fit⟩
      exact decide_eq_true (cut.mpr ⟨a,by simpa only [pin_preserves_score,conditioned_score] using fit⟩)
  simp only [scanMasks,List.any_eq_true,branch]
  constructor
  · rintro ⟨on,_,a,yes⟩
    exact ⟨_,yes⟩
  · rintro ⟨a,yes⟩
    obtain ⟨on,seen,same⟩ := masks_complete fit (switch flip a)
    exact ⟨on,seen,switch flip a,by simpa only [same,switch_involution] using yes⟩

def solve (cap : Nat) (q : Query) : Option Bool :=
  let rows := merge q.1
  (locate cap rows).map fun p => scanMasks cap (rows.map (conditioned p.2.contains),q.2) p.1

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (found : solve cap q = some b) :
    b = true ↔ within q.1 q.2 := by
  obtain ⟨p,ready,rfl⟩ := Option.map_eq_some_iff.mp found
  have valid := locate_sound ready
  exact (scan_masks_exact (q := (merge q.1,q.2)) valid.1 valid.2).trans
    (by simp only [within,merge_preserves_score])

theorem solve_missing (cap : Nat) (q : Query) :
    solve cap q = none ↔ ¬∃ xs ∈ candidates cap (merge q.1), ∃ a, Compatible (freeRows (merge q.1) xs) a := by
  rw [← locate_missing]
  cases h : locate cap (merge q.1) <;> simp [solve,h]

theorem preserves_old_answer (cap : Nat) {q : Query} {b : Bool} (prior : SignedInteraction.solve q = some b) :
    solve cap q = some b := by
  cases h : solve cap q with
  | some b' =>
    congr 1
    exact Bool.eq_iff_iff.mpr ((solve_exact h).trans (SignedInteraction.solve_exact prior).symm)
  | none =>
    have original : ∃ a, Compatible (merge q.1) a := by
      by_contra absent
      have no := (SignedInteraction.solve_missing q).mpr absent
      rw [prior] at no
      contradiction
    exact False.elim ((solve_missing cap q).mp h ⟨[],by simp [candidates],by simpa [freeRows] using original⟩)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins
