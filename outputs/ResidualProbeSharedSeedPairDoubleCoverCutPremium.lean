import ResidualProbeSharedSeedPairDoubleCoverCutForcedPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

open Pivot (drop)
open Articulation (Priced tieProbe checkTie tieTreeBound localPins local_pins_exact)

def surcharge (h : Edges) (pins : List Nat) : Nat :=
  forcedCost h (localPins h pins)-minimumCost h

def totalSurcharge (parts : List Edges) (pins : List Nat) : Nat :=
  (parts.map fun h => surcharge h pins).sum

theorem surcharge_exact (h : Edges) (pins : List Nat) (unique : pins.Nodup) :
    minimumCost h+surcharge h pins = forcedCost h (localPins h pins) := by
  have nodup : (localPins h pins).Nodup := unique.filter _
  have le := base_le_forced_price h nodup
  unfold surcharge
  omega

theorem all_surcharges_exact (parts : List Edges) (pins : List Nat) (unique : pins.Nodup) :
    (parts.map minimumCost).sum+totalSurcharge parts pins =
      (parts.map fun h => forcedCost h (localPins h pins)).sum := by
  induction parts with
  | nil => rfl
  | cons h tail ih =>
    simp only [List.map_cons,List.sum_cons,totalSurcharge] at ih ⊢
    have first := surcharge_exact h pins unique
    omega

private theorem local_probe_cost (h : Edges) (pins : List Nat) (unique : pins.Nodup) (extra : Nat) :
    (tieProbe h (localPins h pins) (minimumCost h+extra)).1 = true ↔ surcharge h pins ≤ extra := by
  have nodup : (localPins h pins).Nodup := unique.filter _
  have active : localPins h pins ⊆ vertices h := fun x hx => ((local_pins_exact h pins x).mp hx).2
  have exactCost := forced_price_exact nodup h (minimumCost h+extra)
  have price := surcharge_exact h pins unique
  rw [Articulation.tie_probe_exact nodup active]
  change ForcedWithin h (localPins h pins) (minimumCost h+extra) ↔ _
  rw [exactCost,← price]
  omega

theorem base_probe_cost (h : Edges) (pins : List Nat) (unique : pins.Nodup) :
    (checkTie pins (h,minimumCost h)).1 = true ↔ surcharge h pins = 0 := by
  by_cases empty : (localPins h pins).isEmpty = true
  · have nil := List.isEmpty_iff.mp empty
    have none : drop h [] = h := by simp [drop]
    simp [checkTie,surcharge,nil,forcedCost,none]
  · simpa only [checkTie,ite_eq_right empty,Nat.add_zero,Nat.le_zero] using local_probe_cost h pins unique 0

theorem extra_probe_bound (h : Edges) (pins : List Nat) (unique : pins.Nodup) (extra : Nat) :
    (tieProbe h (localPins h pins) (minimumCost h+extra)).2+1 ≤ Nat.fib (gap h+2*extra+3) := by
  let req := localPins h pins
  let k := minimumCost h+extra
  by_cases fit : req.length ≤ k ∧ paidRelaxation h req ≤ 2*k
  · have nodup : req.Nodup := unique.filter _
    have active : req ⊆ vertices h := fun x hx => ((local_pins_exact h pins x).mp hx).2
    obtain ⟨t,_,hit,size,_,_⟩ := extend_relaxation nodup active
    have lower := (relaxation_exact h).2 t hit
    rw [size] at lower
    have viable : relaxation (drop h req) ≤ 2*(k-req.length) := by
      obtain ⟨charge,paid⟩ := fit
      unfold paidRelaxation at paid
      omega
    have compare := viable_branch_slack (g := h) (pins := req) (s := 0) fit.1 viable (by simpa using lower)
    have root := gap_add_relaxation h
    have parent : slack (h,k) = gap h+2*extra := by unfold slack k; dsimp only; omega
    have cap : slack (drop h req,k-req.length) ≤ gap h+2*extra := by
      simpa only [Nat.add_zero,parent] using compare
    change (tieProbe h req k).2+1 ≤ Nat.fib (gap h+2*extra+3)
    rw [tieProbe,ite_eq_left fit]
    exact (solve_search_tree_bound (drop h req,k-req.length)).1.trans
      (Nat.fib_mono (Nat.add_le_add_right cap 3))
  · change (tieProbe h req k).2+1 ≤ Nat.fib (gap h+2*extra+3)
    rw [tieProbe,ite_eq_right fit]
    exact (by decide : 1 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))

def spendPremium (pins : List Nat) : Priced → Nat → SearchResult
  | [],_ => (true,0)
  | p::tail,room =>
    let first := checkTie pins p
    if first.1 then
      let rest := spendPremium pins tail room
      (rest.1,first.2+rest.2)
    else if room = 0 then first else
      let second := tieProbe p.1 (localPins p.1 pins) (p.2+1)
      if second.1 then
        let rest := spendPremium pins tail (room-1)
        (rest.1,first.2+second.2+rest.2)
      else (false,first.2+second.2)

theorem spend_premium_exact (parts : List Edges) (pins : List Nat) (unique : pins.Nodup)
    (room : Nat) (cap : room ≤ 1) :
    (spendPremium pins (parts.map fun h => (h,minimumCost h)) room).1 = true ↔
      totalSurcharge parts pins ≤ room := by
  induction parts generalizing room with
  | nil => simp [spendPremium,totalSurcharge]
  | cons h tail ih =>
    let next := totalSurcharge tail pins
    let fee := surcharge h pins
    let first := checkTie pins (h,minimumCost h)
    let second := tieProbe h (localPins h pins) (minimumCost h+1)
    have cost : totalSurcharge (h::tail) pins = fee+next := rfl
    rw [cost]
    by_cases tied : first.1 = true
    · have free : fee = 0 := (base_probe_cost h pins unique).mp tied
      simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,tied,ite_true,
        free,Nat.zero_add]
      exact ih room cap
    · have positive : 0 < fee := Nat.pos_of_ne_zero (fun h' => tied ((base_probe_cost h pins unique).mpr h'))
      have noFirst : first.1 = false := Bool.eq_false_iff.mpr tied
      by_cases empty : room = 0
      · simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
          noFirst,Bool.false_eq_true,ite_false,empty,ite_true,false_iff]
        omega
      · by_cases fit : second.1 = true
        · have one : fee ≤ 1 := (local_probe_cost h pins unique 1).mp fit
          have spent : fee+next ≤ room ↔ next ≤ room-1 := by omega
          simpa only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
            ← show second = tieProbe h (localPins h pins) (minimumCost h+1) from rfl,
            noFirst,Bool.false_eq_true,empty,fit,ite_true,ite_false,spent] using ih (room-1) (by omega)
        · have over : 1 < fee := Nat.lt_of_not_ge (fun h' => fit ((local_probe_cost h pins unique 1).mpr h'))
          have noSecond : second.1 = false := Bool.eq_false_iff.mpr fit
          simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
            ← show second = tieProbe h (localPins h pins) (minimumCost h+1) from rfl,
            noFirst,noSecond,empty,ite_false,Bool.false_eq_true,false_iff]
          omega

def extraPeak : List Edges → Nat
  | [] => 0
  | h::tail => max (Nat.fib (gap h+5)-1) (extraPeak tail)

theorem spend_premium_nodes (parts : List Edges) (pins : List Nat) (unique : pins.Nodup)
    (room : Nat) (cap : room ≤ 1) :
    (spendPremium pins (parts.map fun h => (h,minimumCost h)) room).2 ≤
      tieTreeBound parts+(if room = 0 then 0 else extraPeak parts) := by
  induction parts generalizing room with
  | nil => simp [spendPremium,tieTreeBound,extraPeak]
  | cons h tail ih =>
    let first := checkTie pins (h,minimumCost h)
    let second := tieProbe h (localPins h pins) (minimumCost h+1)
    have charged := Articulation.check_tie_bound h pins unique
    have one : first.2 ≤ Nat.fib (gap h+3)-1 := by dsimp only [first]; omega
    have bigger := extra_probe_bound h pins unique 1
    have two : second.2 ≤ Nat.fib (gap h+5)-1 := by
      have index : gap h+2*1+3 = gap h+5 := by omega
      rw [index] at bigger
      dsimp only [second]
      omega
    have localPeak : Nat.fib (gap h+5)-1 ≤ extraPeak (h::tail) := le_max_left ..
    have tailPeak : extraPeak tail ≤ extraPeak (h::tail) := le_max_right ..
    have sum : tieTreeBound (h::tail) = Nat.fib (gap h+3)-1+tieTreeBound tail := rfl
    by_cases tied : first.1 = true
    · have rest := ih room cap
      rw [sum]
      simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,tied,ite_true]
      by_cases empty : room = 0
      · simp only [empty,ite_true] at rest ⊢
        omega
      · simp only [empty,ite_false] at rest ⊢
        omega
    · have noFirst : first.1 = false := Bool.eq_false_iff.mpr tied
      by_cases empty : room = 0
      · simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
          noFirst,Bool.false_eq_true,
          ite_false,empty,ite_true,sum]
        omega
      · rw [sum,ite_eq_right empty]
        by_cases fit : second.1 = true
        · have spent : room-1 = 0 := by omega
          have rest := ih 0 (by omega)
          change (spendPremium pins (tail.map fun p => (p,minimumCost p)) 0).2 ≤ tieTreeBound tail at rest
          simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
            ← show second = tieProbe h (localPins h pins) (minimumCost h+1) from rfl,
            noFirst,Bool.false_eq_true,empty,fit,ite_true,ite_false,spent]
          omega
        · have noSecond : second.1 = false := Bool.eq_false_iff.mpr fit
          simp only [List.map_cons,spendPremium,← show first = checkTie pins (h,minimumCost h) from rfl,
            ← show second = tieProbe h (localPins h pins) (minimumCost h+1) from rfl,
            noFirst,noSecond,Bool.false_eq_true,empty,ite_false]
          omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
