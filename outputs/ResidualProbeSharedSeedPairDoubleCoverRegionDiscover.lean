import ResidualProbeSharedSeedPairDoubleCoverRegionBranch

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop neighbors)

abbrev Price := Nat × Nat

def nonloopNames (g : Edges) : List Nat := (vertices g).filter fun v => !g.contains (v,v)

def prices (g : Edges) : List Price :=
  (nonloopNames g).map fun v => (v,paidRelaxation g (neighbors g v))

theorem mem_nonloop {g : Edges} {v : Nat} : v ∈ nonloopNames g ↔ v ∈ vertices g ∧ (v,v) ∉ g := by
  simp [nonloopNames,Bool.eq_false_iff]

theorem prices_exact {g : Edges} {p : Price} : p ∈ prices g ↔
    p.1 ∈ vertices g ∧ (p.1,p.1) ∉ g ∧ p.2 = paidRelaxation g (neighbors g p.1) := by
  rcases p with ⟨v,amount⟩
  simp [prices,mem_nonloop,eq_comm,Prod.mk.injEq,and_assoc]

def leastPrice (ps : List Price) : Nat :=
  let costs := ps.map Prod.snd
  costs.foldl min (costs.sum+1)

def cheapest (ps : List Price) : Option Price := ps.find? fun p => p.2 == leastPrice ps

private theorem fold_min_lower (xs : List Nat) (initial bound : Nat) :
    bound ≤ xs.foldl min initial ↔ bound ≤ initial ∧ ∀ x ∈ xs, bound ≤ x := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons,ih,le_min_iff,and_assoc]

private theorem fold_min_source (xs : List Nat) (initial : Nat) :
    xs.foldl min initial = initial ∨ xs.foldl min initial ∈ xs := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases ih (min initial x) with same | here
    · by_cases smaller : initial ≤ x
      · exact .inl (same.trans (min_eq_left smaller))
      · exact .inr (List.mem_cons.mpr (.inl (same.trans (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge smaller))))))
    · exact .inr (List.mem_cons.mpr (.inr here))

theorem cheapest_correct {ps : List Price} {p : Price} (found : cheapest ps = some p) :
    p ∈ ps ∧ ∀ q ∈ ps, p.2 ≤ q.2 := by
  have passed : (p.2 == leastPrice ps) = true :=
    List.find?_some (p := fun q : Price => q.2 == leastPrice ps) found
  have equal : p.2 = leastPrice ps := beq_iff_eq.mp passed
  have bounds := fold_min_lower (ps.map Prod.snd) ((ps.map Prod.snd).sum+1) (leastPrice ps)
  refine ⟨List.mem_of_find?_eq_some found,fun q used => ?_⟩
  rw [equal]
  exact ((bounds.mp le_rfl).2 _ (List.mem_map_of_mem used))

theorem cheapest_exists {ps : List Price} (nonempty : ps ≠ []) : (cheapest ps).isSome := by
  obtain ⟨p,there⟩ := List.exists_mem_of_ne_nil ps nonempty
  let xs := ps.map Prod.snd
  let seed := xs.sum+1
  have pIn : p.2 ∈ xs := List.mem_map_of_mem there
  have le := ((fold_min_lower xs seed (leastPrice ps)).mp le_rfl).2 _ pIn
  have large : p.2 < seed := Nat.lt_succ_of_le (List.le_sum_of_mem pIn)
  have comparison : xs.foldl min seed ≤ p.2 := le
  have fromRows : leastPrice ps ∈ xs :=
    (fold_min_source xs seed).resolve_left (fun eq => Nat.not_le_of_gt large (eq ▸ comparison))
  obtain ⟨q,used,eq⟩ := List.mem_map.mp fromRows
  cases result : cheapest ps with
  | none => exact ((List.find?_eq_none.mp result) q used) (beq_iff_eq.mpr eq) |>.elim
  | some q => rfl

abbrev RegionPlan := Nat × Block

def plan (g : Edges) : Option RegionPlan :=
  if (Tie.pick g).isSome then none else
    (cheapest (prices g)).map fun p => (p.2-(vertices g).length,recoveredBlock g p.1)

theorem plan_correct {g : Edges} {p : RegionPlan} (found : plan g = some p) :
    Tie.pick g = none ∧ 0 < p.1 ∧ SurplusAtLeast g p.1 ∧ Region g p.2 p.1 := by
  cases fixed : Tie.pick g with
  | some w => simp [plan,fixed] at found
  | none =>
    have mapped : (cheapest (prices g)).map
        (fun p => (p.2-(vertices g).length,recoveredBlock g p.1)) = some p := by simpa [plan,fixed] using found
    obtain ⟨record,chosen,rfl⟩ := Option.map_eq_some_iff.mp mapped
    have minRecord := cheapest_correct chosen
    obtain ⟨active,noLoop,same⟩ := prices_exact.mp minRecord.1
    let d := record.2-(vertices g).length
    have base := omission_has_margin (surplus_one_of_fixed fixed) active noLoop
    rw [← same] at base
    have value : record.2 = (vertices g).length+d := by unfold d; omega
    have atLeast : SurplusAtLeast g d := by
      apply margin_from_omissions
      intro v live valid
      have seen : (v,paidRelaxation g (neighbors g v)) ∈ prices g := prices_exact.mpr ⟨live,valid,rfl⟩
      have low := minRecord.2 _ seen
      rw [← value]
      exact low
    have positive : 0 < d := by unfold d; omega
    exact ⟨rfl,positive,atLeast,recovered_region active noLoop (same.symm.trans value)⟩

theorem plan_exists {g : Edges} {v : Nat} (fixed : Tie.pick g = none)
    (live : v ∈ vertices g) (noLoop : (v,v) ∉ g) : (plan g).isSome := by
  have seen : (v,paidRelaxation g (neighbors g v)) ∈ prices g := prices_exact.mpr ⟨live,noLoop,rfl⟩
  have nonempty : prices g ≠ [] := fun h => List.not_mem_nil (h ▸ seen)
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (cheapest_exists nonempty)
  simp [plan,fixed,found]

theorem planned_margin_iff {g : Edges} {p : RegionPlan} (found : plan g = some p) (s : Nat) :
    SurplusAtLeast g s ↔ s ≤ p.1 := by
  obtain ⟨_,_,minimum,ok⟩ := plan_correct found
  constructor
  · intro margin
    have side : p.2.2.1.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr ok.anchor⟩
    have bound := margin side
      (fun _ hx => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp hx)))
      (fun _ hx => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp hx))) ok.apart
      (fun e he => ⟨fun hx => List.mem_toFinset.mpr ((ok.links e he).1 (List.mem_toFinset.mp hx)),
        fun hx => List.mem_toFinset.mpr ((ok.links e he).2 (List.mem_toFinset.mp hx))⟩)
    rw [List.toFinset_card_of_nodup ok.sideUnique,List.toFinset_card_of_nodup ok.headUnique,ok.headLength] at bound
    omega
  · intro smaller i h live iIn hIn apart links
    exact (Nat.add_le_add_left smaller _).trans (minimum live iIn hIn apart links)

def surviving (q : Tie.FixedPoint.Query) (pins : List Nat) : Option Tie.FixedPoint.Query :=
  let r := (drop q.1 pins,q.2-pins.length)
  if pins.length ≤ q.2 ∧ relaxation r.1 ≤ 2*r.2 then some r else none

def children (q : Tie.FixedPoint.Query) (b : Block) :
    Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query :=
  (surviving q b.2.1,surviving q b.2.2)

def prepare (q : Tie.FixedPoint.Query) : Option (Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query) :=
  (plan q.1).map fun p => children q p.2

theorem surviving_exact (q : Tie.FixedPoint.Query) (pins : List Nat) :
    (∃ r, surviving q pins = some r ∧ Tie.FixedPoint.within r) ↔
      pins.length ≤ q.2 ∧ Tie.FixedPoint.within (drop q.1 pins,q.2-pins.length) := by
  let r := (drop q.1 pins,q.2-pins.length)
  by_cases safe : pins.length ≤ q.2 ∧ relaxation r.1 ≤ 2*r.2
  · have chosen : surviving q pins = some r := ite_eq_left safe
    simp [chosen,safe.1,r]
  · have impossible : ¬(pins.length ≤ q.2 ∧ Tie.FixedPoint.within r) := by
      rintro ⟨charge,hit⟩
      exact safe ⟨charge,Nat.le_of_not_gt (fun over => relaxation_prunes over hit)⟩
    have rejected : surviving q pins = none := ite_eq_right safe
    exact iff_of_false (by simp [rejected]) impossible

theorem prepared_exact {q : Tie.FixedPoint.Query} {p : Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query}
    (found : prepare q = some p) : Tie.FixedPoint.within q ↔
      (∃ r, p.1 = some r ∧ Tie.FixedPoint.within r) ∨ (∃ r, p.2 = some r ∧ Tie.FixedPoint.within r) := by
  obtain ⟨r,accepted,rfl⟩ := Option.map_eq_some_iff.mp found
  have ⟨_,_,margin,region⟩ := plan_correct accepted
  change Tie.FixedPoint.within (q.1,q.2) ↔ _
  rw [split_region_exact region margin]
  exact or_congr (surviving_exact q r.2.2.1).symm (surviving_exact q r.2.2.2).symm

theorem surviving_data {q : Tie.FixedPoint.Query} {pins : List Nat} {child : Tie.FixedPoint.Query}
    (found : surviving q pins = some child) :
    child = (drop q.1 pins,q.2-pins.length) ∧ pins.length ≤ q.2 ∧ relaxation child.1 ≤ 2*child.2 := by
  unfold surviving at found
  dsimp only at found
  split at found
  · rename_i passes
    have same := Option.some.inj found
    exact ⟨same.symm,passes.1,by rw [← same]; exact passes.2⟩
  · simp at found

theorem prepared_decrease {q : Tie.FixedPoint.Query} {p : Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query}
    (found : prepare q = some p) :
    ∃ planResult, plan q.1 = some planResult ∧
      (∀ child, p.1 = some child → slack child+min planResult.2.2.1.length planResult.1 ≤ slack q) ∧
      (∀ child, p.2 = some child → slack child+planResult.1 = slack q) := by
  obtain ⟨r,accepted,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨fixed,_,margin,ok⟩ := plan_correct accepted
  refine ⟨r,accepted,?_,?_⟩
  · intro child selected
    obtain ⟨rfl,pays,viable⟩ := surviving_data selected
    exact viable_side_decrease fixed ok margin pays viable
  · intro child selected
    obtain ⟨rfl,pays,viable⟩ := surviving_data selected
    exact viable_head_exact_decrease fixed ok margin pays viable

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
