import ResidualProbeSharedSeedPairDoubleCoverArticulationGlue

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation

open Pivot (drop drop_iff neighbors)
open Cslib.Logic.PL

def checkTie (pins : List Nat) (p : Edges × Nat) : SearchResult :=
  let required := localPins p.1 pins
  if required.isEmpty then (true,0) else tieProbe p.1 required p.2

theorem check_tie_exact (h : Edges) (pins : List Nat) (unique : pins.Nodup) :
    (checkTie pins (h,minimumCost h)).1 = true ↔ ScopedTie h pins (minimumCost h) := by
  cases required : localPins h pins with
  | nil =>
    obtain ⟨s,legal,hit,size⟩ := (minimum_cost_exact h).1
    simp only [checkTie,required,List.isEmpty_nil,ite_true,ScopedTie]
    exact ⟨fun _ => ⟨s,legal,hit,by simp,size.le⟩,fun _ => trivial⟩
  | cons v tail => simpa only [checkTie,required,List.isEmpty_cons,Bool.false_eq_true,ite_false,ScopedTie] using
      local_tie_probe_exact h pins unique

theorem check_tie_bound (h : Edges) (pins : List Nat) (unique : pins.Nodup) :
    (checkTie pins (h,minimumCost h)).2+1 ≤ Nat.fib (gap h+3) := by
  by_cases empty : (localPins h pins).isEmpty = true
  · simp only [checkTie,empty,ite_true,Nat.zero_add]
    exact (by decide : 1 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  · have nodup : (localPins h pins).Nodup := unique.filter _
    have active : localPins h pins ⊆ vertices h := fun x hx => ((local_pins_exact h pins x).mp hx).2
    simpa only [checkTie,ite_eq_right empty] using tie_probe_bound nodup active

def checkTies (pins : List Nat) : Priced → SearchResult
  | [] => (true,0)
  | p::tail =>
    let first := checkTie pins p
    if first.1 then
      let rest := checkTies pins tail
      (rest.1,first.2+rest.2)
    else first

theorem check_ties_exact (parts : List Edges) (pins : List Nat) (unique : pins.Nodup) :
    (checkTies pins (parts.map fun h => (h,minimumCost h))).1 = true ↔
      ∀ h ∈ parts, ScopedTie h pins (minimumCost h) := by
  induction parts with
  | nil => simp [checkTies]
  | cons h tail ih =>
    cases answer : (checkTie pins (h,minimumCost h)).1 <;>
      have equivalence := check_tie_exact h pins unique <;> rw [answer] at equivalence <;>
      simp [checkTies,answer,equivalence.symm,ih]

def tieTreeBound (parts : List Edges) : Nat :=
  (parts.map fun h => Nat.fib (gap h+3)-1).sum

theorem check_ties_bound (parts : List Edges) (pins : List Nat) (unique : pins.Nodup) :
    (checkTies pins (parts.map fun h => (h,minimumCost h))).2 ≤ tieTreeBound parts := by
  induction parts with
  | nil => simp [checkTies,tieTreeBound]
  | cons h tail ih =>
    have first := check_tie_bound h pins unique
    have head : (checkTie pins (h,minimumCost h)).2 ≤ Nat.fib (gap h+3)-1 := by omega
    cases answer : (checkTie pins (h,minimumCost h)).1
    · simp only [List.map_cons,checkTies,answer,tieTreeBound,List.sum_cons]
      exact head.trans (Nat.le_add_right ..)
    · simp only [List.map_cons,checkTies,answer,ite_true,tieTreeBound,List.sum_cons]
      exact Nat.add_le_add head ih

def pricedTotal (parts : Priced) : Nat := (parts.map Prod.snd).sum

theorem priced_total_base (h : Edges) :
    pricedTotal ((Components.split h).map fun p => (p,minimumCost p)) = baseCost h := by
  simp only [pricedTotal,baseCost,List.map_map,Function.comp_def]

def allActive (h : Edges) (pins : List Nat) : Bool := pins.all fun x => (vertices h).contains x

theorem all_active_exact (h : Edges) (pins : List Nat) :
    allActive h pins = true ↔ pins ⊆ vertices h := by simp [allActive,List.all_eq_true,List.subset_def]

def resolvePrice (g h : Edges) (v k : Nat) (parts : Priced) : SearchResult :=
  if pricedTotal parts < k then (true,0) else
    let pins := neighbors g v
    if allActive h pins then checkTies pins parts else (false,0)

def atRoot (g : Edges) (v k : Nat) : SearchResult :=
  let h := drop g [v]
  let price := fundedPrices h k
  match price.1 with
  | none => (false,price.2)
  | some parts =>
    let answer := resolvePrice g h v k parts
    (answer.1,price.2+answer.2)

theorem root_lower (g : Edges) (v k : Nat) (feasible : Tie.FixedPoint.within (g,k)) :
    baseCost (drop g [v]) ≤ k := by
  obtain ⟨s,hit,count⟩ := feasible
  exact ((optimum_base (drop g [v])).2 s (fun e used => hit e (drop_iff.mp used).1)).trans count

theorem root_include {g : Edges} {v k : Nat} (active : v ∈ vertices g)
    (enough : baseCost (drop g [v]) < k) : Tie.FixedPoint.within (g,k) := by
  have plan := force_budget (g := g) (pins := [v]) (k := k) (by simp) (by simpa using active)
  have remainder : Tie.FixedPoint.within (drop g [v],k-1) :=
    (Pendant.within_cost (optimum_base (drop g [v])) _).mpr (by omega)
  obtain ⟨s,hit,_,count⟩ := plan.mpr ⟨by simp; omega,remainder⟩
  exact ⟨s,hit,count⟩

theorem root_at_base (g : Edges) (v : Nat) (active : v ∈ vertices g) :
    Tie.FixedPoint.within (g,baseCost (drop g [v])) ↔
      ∃ s : Finset Nat, edgeCover (drop g [v]) s ∧ (neighbors g v).toFinset ⊆ s ∧
        s.card ≤ baseCost (drop g [v]) := by
  let h := drop g [v]
  constructor
  · rintro ⟨s,hit,count⟩
    have absent : v ∉ s := by
      intro marked
      have plan := force_budget (g := g) (pins := [v]) (k := baseCost h) (by simp) (by simpa using active)
      obtain ⟨pay,within⟩ := plan.mp ⟨s,hit,by simpa using marked,count⟩
      have residual := (Pendant.within_cost (optimum_base h) _).mp within
      change 1 ≤ baseCost h at pay
      change baseCost h ≤ baseCost h-1 at residual
      omega
    refine ⟨s,fun e used => hit e (drop_iff.mp used).1,?_,count⟩
    intro x hx
    exact (Pivot.neighbors_iff.mp (List.mem_toFinset.mp hx)).elim (fun e => (hit _ e).resolve_left absent)
      (fun e => (hit _ e).resolve_right absent)
  · rintro ⟨s,hit,pins,count⟩
    refine ⟨s,?_,count⟩
    intro e used
    obtain ⟨a,b⟩ := e
    by_cases left : a = v
    · subst a
      exact .inr (pins (List.mem_toFinset.mpr (Pivot.neighbors_iff.mpr (.inl used))))
    by_cases right : b = v
    · subst b
      exact .inl (pins (List.mem_toFinset.mpr (Pivot.neighbors_iff.mpr (.inr used))))
    exact hit _ (drop_iff.mpr ⟨used,by simpa using left,by simpa using right⟩)

theorem resolve_at_base (g : Edges) (v : Nat) (active : v ∈ vertices g) :
    let h := drop g [v]
    (resolvePrice g h v (baseCost h) ((Components.split h).map fun p => (p,minimumCost p))).1 = true ↔
      Tie.FixedPoint.within (g,baseCost h) := by
  dsimp only
  let h := drop g [v]
  let pins := neighbors g v
  have unique := Pivot.neighbors_nodup g v
  rw [root_at_base g v active,force_at_base]
  simp only [resolvePrice,priced_total_base,lt_irrefl,ite_false]
  change (if allActive h pins then checkTies pins _ else (false,0)).1 = true ↔
    pins ⊆ vertices h ∧ ∀ part ∈ Components.split h, ScopedTie part pins (minimumCost part)
  by_cases present : allActive h pins = true
  · rw [ite_eq_left present,check_ties_exact _ _ unique,and_iff_right ((all_active_exact h pins).mp present)]
  · rw [ite_eq_right present]
    simp [show ¬pins ⊆ vertices h from fun h' => present ((all_active_exact h pins).mpr h')]

theorem at_root_exact (g : Edges) (v k : Nat) (active : v ∈ vertices g) :
    (atRoot g v k).1 = true ↔ Tie.FixedPoint.within (g,k) := by
  let h := drop g [v]
  have priced := funded_prices_spec h k
  change (fundedPrices h k).1 = if baseCost h ≤ k then some _ else none at priced
  by_cases fits : baseCost h ≤ k
  · have known : (fundedPrices h k).1 = some ((Components.split h).map fun p => (p,minimumCost p)) :=
      by simpa only [ite_eq_left fits] using priced
    simp only [atRoot,← show h = drop g [v] from rfl,known]
    by_cases spare : baseCost h < k
    · simpa only [resolvePrice,priced_total_base,ite_eq_left spare,true_iff] using root_include active spare
    · have eq : k = baseCost h := by omega
      rw [eq]
      exact resolve_at_base g v active
  · have missing : (fundedPrices h k).1 = none := by simpa only [ite_eq_right fits] using priced
    simp only [atRoot,← show h = drop g [v] from rfl,missing,Bool.false_eq_true,false_iff]
    exact fun cover => fits (root_lower g v k cover)

theorem at_root_nodes (g : Edges) (v k : Nat) :
    (atRoot g v k).2 ≤
      budgetTreeBound (Components.split (drop g [v])) (slack (drop g [v],k))+
        tieTreeBound (Components.split (drop g [v])) := by
  let h := drop g [v]
  have start := solve_factored_budget_tree_bound (h,k)
  rw [← funded_prices_nodes] at start
  have priced := funded_prices_spec h k
  change (fundedPrices h k).1 = if baseCost h ≤ k then some _ else none at priced
  by_cases fits : baseCost h ≤ k
  · have known : (fundedPrices h k).1 = some ((Components.split h).map fun p => (p,minimumCost p)) :=
      by simpa only [ite_eq_left fits] using priced
    simp only [atRoot,← show h = drop g [v] from rfl,known,resolvePrice,priced_total_base]
    apply Nat.add_le_add start
    split
    · exact Nat.zero_le _
    · split
      · exact check_ties_bound _ _ (Pivot.neighbors_nodup g v)
      · exact Nat.zero_le _
  · have missing : (fundedPrices h k).1 = none := by simpa only [ite_eq_right fits] using priced
    simp only [atRoot,← show h = drop g [v] from rfl,missing]
    exact start.trans (Nat.le_add_right ..)

theorem at_root_off_base_nodes (g : Edges) (v k : Nat) (off : k ≠ baseCost (drop g [v])) :
    (atRoot g v k).2 = (solveFactoredMeasured (drop g [v],k)).2 := by
  let h := drop g [v]
  have priced := funded_prices_spec h k
  change (fundedPrices h k).1 = if baseCost h ≤ k then some _ else none at priced
  rw [← funded_prices_nodes]
  by_cases fits : baseCost h ≤ k
  · have spare : baseCost h < k := by
      change k ≠ baseCost h at off
      omega
    simp only [atRoot,← show h = drop g [v] from rfl,priced,ite_eq_left fits,resolvePrice,
      priced_total_base,ite_eq_left spare,Nat.add_zero]
  · simp only [atRoot,← show h = drop g [v] from rfl,priced,ite_eq_right fits]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation
