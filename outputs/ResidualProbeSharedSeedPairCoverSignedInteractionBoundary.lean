import ResidualProbeSharedSeedPairCoverSignedInteractionBridgeRepeat

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary

open TwoPortPrices (Prices atMask)
open Bridge (priceFromPlan sums_split)
open Factor (score_append)

def ports (p : Nat × Nat) : List Nat := [p.1,p.2]

def selected (p : Nat × Nat) (x y : Bool) : List Nat :=
  (if x then [p.1] else []) ++ (if y then [p.2] else [])

def fixedRows (rows : List Term) (p : Nat × Nat) (x y : Bool) : List Term :=
  rows.map (Pins.pinned (ports p) (selected p x y))

private theorem oriented_neutral (r : Term) (flip : Assignment)
    (same : diagonal r.2 = offDiagonal r.2) :
    diagonal (conditioned flip r).2 = offDiagonal (conditioned flip r).2 := by
  cases x : flip r.1.1 <;> cases y : flip r.1.2 <;>
    simp [conditioned,retable,atMask,diagonal,offDiagonal,Prices.empty,Prices.left,
      Prices.right,Prices.both,x,y] at * <;> omega

theorem fixed_minimum {cap : Nat} {rows : List Term} {p : Nat × Nat} {plan : Pins.Plan}
    (ready : Pins.locate cap (Pins.freeRows rows (ports p)) = some plan) (x y : Bool) :
    Minimum (fixedRows rows p x y) (priceFromPlan cap (fixedRows rows p x y) plan) := by
  obtain ⟨fits,frame⟩ := Pins.locate_sound ready
  apply Pins.mask_minimum fits
  intro s hs
  obtain ⟨seen,outLeft,outRight⟩ := Pins.free_rows_mem.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
  by_cases touched : r.1.1 ∈ ports p ∨ r.1.2 ∈ ports p
  · exact .inr (oriented_neutral _ _ (Pins.touched_is_neutral _ _ _ touched)).le
  · have left : r.1.1 ∉ ports p := fun h => touched (.inl h)
    have right : r.1.2 ∉ ports p := fun h => touched (.inr h)
    have same := Pins.untouched_unchanged (ports p) (selected p x y) r left right
    rw [same] at outLeft outRight ⊢
    exact frame r (Pins.free_rows_mem.mpr ⟨Pins.free_rows_mem.mpr ⟨hr,left,right⟩,outLeft,outRight⟩)

def summary (cap : Nat) (rows : List Term) (p : Nat × Nat) (plan : Pins.Plan) : Term :=
  let price (x y : Bool) := priceFromPlan cap (fixedRows rows p x y) plan
  (p,(price false false,price true false,price false true,price true true))

theorem summary_value (cap : Nat) (rows : List Term) (p : Nat × Nat) (plan : Pins.Plan) (a : Assignment) :
    score [summary cap rows p plan] a = priceFromPlan cap (fixedRows rows p (a p.1) (a p.2)) plan := by
  cases x : a p.1 <;> cases y : a p.2 <;> simp [score,summary,atMask,x,y]

def owns (inner : Nat → Bool) (r : Term) : Bool := inner r.1.1 || inner r.1.2

def blocks (rows : List Term) (inner : Nat → Bool) : List Term × List Term :=
  (rows.filter (owns inner),rows.filter fun r => !(owns inner r))

private theorem block_scores (rows : List Term) (inner : Nat → Bool) (a : Assignment) :
    score (blocks rows inner).1 a + score (blocks rows inner).2 a = score rows a :=
  sums_split rows (owns inner) _

private theorem score_agrees {rows : List Term} {a b : Assignment}
    (same : ∀ r ∈ rows, a r.1.1 = b r.1.1 ∧ a r.1.2 = b r.1.2) :
    score rows a = score rows b := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [(same r hr).1,(same r hr).2]

private theorem selected_filter (p : Nat × Nat) (a : Assignment) :
    selected p (a p.1) (a p.2) = (ports p).filter a := by
  cases x : a p.1 <;> cases y : a p.2 <;> simp [selected,ports,x,y]

private theorem pin_is_inner {p : Nat × Nat} {on : List Nat} {a : Assignment} {v : Nat}
    (away : v ∉ ports p) : Pins.pinAssignment (ports p) on a v = a v := by
  simp [Pins.pinAssignment,Pins.pinBit,away]

private theorem pin_is_outer {p : Nat × Nat} {a localA : Assignment} {v : Nat}
    (port : v ∈ ports p) :
    Pins.pinAssignment (ports p) (selected p (a p.1) (a p.2)) localA v = a v := by
  rw [selected_filter]
  cases h : a v <;> simp [Pins.pinAssignment,Pins.pinBit,port,h]

theorem summary_exact {cap : Nat} {rows : List Term} {inner : Nat → Bool} {p : Nat × Nat} {plan : Pins.Plan}
    (portOut : ∀ v ∈ ports p, inner v = false)
    (closed : ∀ r ∈ (blocks rows inner).1,
      (inner r.1.1 = true ∨ r.1.1 ∈ ports p) ∧ (inner r.1.2 = true ∨ r.1.2 ∈ ports p))
    (ready : Pins.locate cap (Pins.freeRows (blocks rows inner).1 (ports p)) = some plan) (k : Nat) :
    within (summary cap (blocks rows inner).1 p plan :: (blocks rows inner).2) k ↔ within rows k := by
  let part := blocks rows inner
  constructor
  · rintro ⟨a,bound⟩
    let patched : Assignment → Assignment := fun l v => if inner v then l v else a v
    let on := selected p (a p.1) (a p.2)
    obtain ⟨localA,minValue⟩ := (fixed_minimum ready (a p.1) (a p.2)).1
    have equals (v : Nat) (h : inner v = true ∨ v ∈ ports p) :
        patched localA v = Pins.pinAssignment (ports p) on localA v := by
      rcases h with localV | outerV
      · have away : v ∉ ports p := fun port => by rw [portOut v port] at localV; contradiction
        rw [pin_is_inner away]
        simp [patched,localV]
      · rw [pin_is_outer outerV]
        simp [patched,portOut v outerV]
    have innerEq : score part.1 (patched localA) =
        priceFromPlan cap (fixedRows part.1 p (a p.1) (a p.2)) plan := by
      calc
        _ = score part.1 (Pins.pinAssignment (ports p) on localA) :=
          score_agrees fun r hr => ⟨equals _ (closed r hr).1,equals _ (closed r hr).2⟩
        _ = score (fixedRows part.1 p (a p.1) (a p.2)) localA :=
          (Pins.pin_preserves_score part.1 (ports p) on localA).symm
        _ = _ := minValue
    have outerEq : score part.2 (patched localA) = score part.2 a := by
      apply score_agrees
      intro r hr
      have no : inner r.1.1 = false ∧ inner r.1.2 = false := by
        simpa [owns] using (List.mem_filter.mp hr).2
      simp [patched,no.1,no.2]
    have eq := block_scores rows inner (patched localA)
    change score part.1 (patched localA) + score part.2 (patched localA) = _ at eq
    rw [innerEq,outerEq] at eq
    change score ([summary cap part.1 p plan] ++ part.2) a ≤ k at bound
    rw [score_append,summary_value,eq] at bound
    exact ⟨patched localA,bound⟩
  · rintro ⟨a,bound⟩
    have fixed : Pins.pinAssignment (ports p) (selected p (a p.1) (a p.2)) a = a := by
      funext v
      by_cases port : v ∈ ports p
      · exact pin_is_outer port
      · exact pin_is_inner port
    have low := (fixed_minimum ready (a p.1) (a p.2)).2 a
    have value : score (fixedRows part.1 p (a p.1) (a p.2)) a = score part.1 a := by
      unfold fixedRows
      rw [Pins.pin_preserves_score,fixed]
    change _ ≤ score (fixedRows part.1 p (a p.1) (a p.2)) a at low
    rw [value] at low
    refine ⟨a,?_⟩
    change score ([summary cap part.1 p plan] ++ part.2) a ≤ k
    rw [score_append,summary_value]
    exact (Nat.add_le_add_right low _).trans ((block_scores rows inner a).trans_le bound)

theorem summary_weight {cap : Nat} {rows : List Term} {p : Nat × Nat} {plan : Pins.Plan}
    (ready : Pins.locate cap (Pins.freeRows rows (ports p)) = some plan) :
    Bridge.termMax (summary cap rows p plan) ≤ Bridge.totalWeight rows := by
  have cell (x y : Bool) : priceFromPlan cap (fixedRows rows p x y) plan ≤ Bridge.totalWeight rows := by
    let a : Assignment := fun _ => false
    have low := (fixed_minimum ready x y).2 a
    unfold fixedRows at low
    rw [Pins.pin_preserves_score] at low
    exact low.trans (Bridge.score_bound _ _)
  exact max_le (max_le (cell false false) (cell true false)) (max_le (cell false true) (cell true true))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary
