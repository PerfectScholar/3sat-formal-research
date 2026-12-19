import ResidualProbeSharedSeedPairDoubleCoverCutGeometry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

open Pivot (drop)
open Articulation (Priced baseCost pricedTotal priced_total_base fundedPrices funded_prices_spec funded_prices_nodes tieTreeBound)

abbrev Packet := List Nat × Nat

def phasePacket (g h : Edges) (boundary selected : List Nat) (spare : Nat) : Option Packet :=
  let pins := demand g boundary selected
  let fee := selected.length+(outsidePins h pins).length
  if internalOK g boundary selected && decide (fee ≤ spare) then some (pins,spare-fee) else none

def phasePackets (g h : Edges) (u v spare : Nat) : List Packet :=
  ((masks u v).filterMap fun selected => phasePacket g h [u,v] selected spare).dedup

theorem phase_packet_exact (g : Edges) (boundary selected : List Nat) (spare : Nat) :
    let h := drop g boundary
    InPhase g boundary selected (baseCost h+spare) ↔
      ∃ p, phasePacket g h boundary selected spare = some p ∧
        totalSurcharge (Components.split h) p.1 ≤ p.2 := by
  dsimp only
  let h := drop g boundary
  let pins := demand g boundary selected
  let fee := selected.length+(outsidePins h pins).length
  let premium := totalSurcharge (Components.split h) pins
  have unique : pins.Nodup := demand_nodup g boundary selected
  have full : forcedCost h pins = baseCost h+(outsidePins h pins).length+premium := by
    rw [forced_price_sum h unique,← all_surcharges_exact _ pins unique]
    unfold baseCost premium
    omega
  change (internalOK g boundary selected = true ∧ selected.length ≤ baseCost h+spare ∧
      ForcedWithin h pins (baseCost h+spare-selected.length)) ↔ _
  rw [forced_price_exact unique,full]
  by_cases internal : internalOK g boundary selected = true
  · have packed : phasePacket g h boundary selected spare = (if fee ≤ spare then some (pins,spare-fee) else none) := by
      change (if (internalOK g boundary selected && decide (fee ≤ spare)) = true then
        some (pins,spare-fee) else none) = _
      simp [internal]
    rw [packed]
    by_cases paid : fee ≤ spare
    · have room : selected.length ≤ baseCost h+spare := by unfold fee at paid; omega
      have budget : baseCost h+(outsidePins h pins).length+premium ≤ baseCost h+spare-selected.length ↔
          premium ≤ spare-fee := by unfold fee at *; omega
      change (internalOK g boundary selected = true ∧ selected.length ≤ baseCost h+spare ∧
        baseCost h+(outsidePins h pins).length+premium ≤ baseCost h+spare-selected.length) ↔ _
      rw [budget]
      simp [internal,paid,room,premium]
      rfl
    · have fail : ¬ (selected.length ≤ baseCost h+spare ∧
        baseCost h+(outsidePins h pins).length+premium ≤ baseCost h+spare-selected.length) := by
        unfold fee at paid
        omega
      simp [internal,paid,fail]
  · simp [phasePacket,internal]

theorem phase_packets_exact (g : Edges) {u v : Nat} (distinct : u ≠ v) (spare : Nat) :
    let h := drop g [u,v]
    Tie.FixedPoint.within (g,baseCost h+spare) ↔
      ∃ p ∈ phasePackets g h u v spare, totalSurcharge (Components.split h) p.1 ≤ p.2 := by
  dsimp only
  rw [two_cut_phases g distinct]
  simp only [phasePackets,List.mem_dedup,List.mem_filterMap,phase_packet_exact]
  aesop

theorem phase_packets_inputs {g h : Edges} {u v spare : Nat} {p : Packet}
    (mem : p ∈ phasePackets g h u v spare) : p.1.Nodup ∧ p.2 ≤ spare := by
  obtain ⟨selected,_,found⟩ := List.mem_filterMap.mp (List.mem_dedup.mp mem)
  unfold phasePacket at found
  dsimp only at found
  split at found
  · cases found
    exact ⟨demand_nodup ..,Nat.sub_le ..⟩
  · contradiction

theorem phase_packets_count (g h : Edges) (u v spare : Nat) (small : spare ≤ 1) :
    (phasePackets g h u v spare).length ≤ 3 := by
  have ruled : phasePacket g h [u,v] [u,v] spare = none := by
    unfold phasePacket
    have no : ¬ ([u,v] : List Nat).length+(outsidePins h (demand g [u,v] [u,v])).length ≤ spare := by
      simp only [List.length_cons,List.length_nil]
      omega
    simp only [no,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]
  unfold phasePackets
  apply (List.dedup_sublist _).length_le.trans
  rw [masks,List.filterMap_cons_none (f := fun s => phasePacket g h [u,v] s spare) ruled]
  exact List.length_filterMap_le _ _

def extraCount (ps : List Packet) : Nat := (ps.filter fun p => decide (0 < p.2)).length

theorem phase_packets_extra_count (g h : Edges) (u v spare : Nat) (small : spare ≤ 1) :
    extraCount (phasePackets g h u v spare) ≤ 1 := by
  let extra := (phasePackets g h u v spare).filter fun p => decide (0 < p.2)
  have unique : extra.Nodup := (List.nodup_dedup _).filter _
  have identifies (p : Packet) (seen : p ∈ extra) :
      phasePacket g h [u,v] [] spare = some p := by
    obtain ⟨seen,room⟩ := List.mem_filter.mp seen
    obtain ⟨s,_,eq⟩ := List.mem_filterMap.mp (List.mem_dedup.mp seen)
    have active := of_decide_eq_true room
    let pins := demand g [u,v] s
    let fee := s.length+(outsidePins h pins).length
    have packed := eq
    change (if (internalOK g [u,v] s && decide (fee ≤ spare)) = true then some (pins,spare-fee) else none) =
      some p at packed
    have zero : s.length = 0 := by
      split at packed
      · have size : p.2 = spare-fee := congrArg Prod.snd (Option.some.inj packed).symm
        unfold fee at size
        omega
      · contradiction
    rwa [List.length_eq_zero_iff.mp zero] at eq
  change extra.length ≤ 1
  cases found : extra with
  | nil => decide
  | cons p tail =>
    have pSeen : p ∈ extra := found.symm ▸ List.mem_cons_self
    have pFree := (List.nodup_cons.mp (found ▸ unique)).1
    have tailEmpty : tail = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have qSeen : q ∈ extra := found.symm ▸ List.mem_cons_of_mem _ hq
      have same : p = q := Option.some.inj ((identifies p pSeen).symm.trans (identifies q qSeen))
      exact pFree (same.symm ▸ hq)
    simp [tailEmpty]

def scanPackets (priced : Priced) : List Packet → SearchResult
  | [] => (false,0)
  | (pins,room)::tail =>
    let answer := spendPremium pins priced room
    if answer.1 then answer else
      let rest := scanPackets priced tail
      (rest.1,answer.2+rest.2)

theorem scan_packets_exact (parts : List Edges) (ps : List Packet)
    (small : ∀ p ∈ ps, p.1.Nodup ∧ p.2 ≤ 1) :
    (scanPackets (parts.map fun h => (h,minimumCost h)) ps).1 = true ↔
      ∃ p ∈ ps, totalSurcharge parts p.1 ≤ p.2 := by
  induction ps with
  | nil => simp [scanPackets]
  | cons head tail ih =>
    obtain ⟨pins,room⟩ := head
    have valid := small (pins,room) (by simp)
    have step := spend_premium_exact parts pins valid.1 room valid.2
    have rest := ih (fun p hp => small p (List.mem_cons_of_mem _ hp))
    cases answer : (spendPremium pins (parts.map fun h => (h,minimumCost h)) room).1 <;>
      rw [answer] at step <;> simp [scanPackets,answer,rest,← step]

theorem scan_packets_nodes (parts : List Edges) (ps : List Packet)
    (small : ∀ p ∈ ps, p.1.Nodup ∧ p.2 ≤ 1) :
    (scanPackets (parts.map fun h => (h,minimumCost h)) ps).2 ≤
      ps.length*tieTreeBound parts+extraCount ps*extraPeak parts := by
  induction ps with
  | nil => simp [scanPackets,extraCount]
  | cons head tail ih =>
    obtain ⟨pins,room⟩ := head
    let tag := if room = 0 then 0 else 1
    have tally : extraCount ((pins,room)::tail) = extraCount tail+tag := by
      by_cases none : room = 0
      · simp [extraCount,none,tag]
      · have someRoom : 0 < room := Nat.pos_of_ne_zero none
        simp [extraCount,none,tag,someRoom,Nat.add_comm]
    have valid := small (pins,room) (by simp)
    have step := spend_premium_nodes parts pins valid.1 room valid.2
    have first : (spendPremium pins (parts.map fun h => (h,minimumCost h)) room).2 ≤
        tieTreeBound parts+tag*extraPeak parts := by
      by_cases none : room = 0 <;> simpa [tag,none] using step
    have rest := ih (fun p hp => small p (List.mem_cons_of_mem _ hp))
    have aggregate := Nat.add_le_add first rest
    simp only [List.length_cons,Nat.succ_mul,tally,Nat.add_mul]
    cases answer : (spendPremium pins (parts.map fun h => (h,minimumCost h)) room).1
    · simp only [scanPackets,answer,Bool.false_eq_true,ite_false]
      omega
    · simp only [scanPackets,answer,ite_true]
      omega

def atCut (g : Edges) (u v k : Nat) : SearchResult :=
  let h := drop g [u,v]
  let priced := fundedPrices h k
  match priced.1 with
  | none => (false,priced.2)
  | some found =>
    let base := pricedTotal found
    if base+2 ≤ k then (true,priced.2)
    else
      let answer := scanPackets found (phasePackets g h u v (k-base))
      (answer.1,priced.2+answer.2)

theorem at_cut_exact (g : Edges) {u v : Nat} (distinct : u ≠ v) (k : Nat) :
    (atCut g u v k).1 = true ↔ Tie.FixedPoint.within (g,k) := by
  let h := drop g [u,v]
  have priced := funded_prices_spec h k
  change (fundedPrices h k).1 = if baseCost h ≤ k then some _ else none at priced
  by_cases fits : baseCost h ≤ k
  · rw [ite_eq_left fits] at priced
    simp only [atCut,← show h = drop g [u,v] from rfl,priced,priced_total_base]
    by_cases paid : baseCost h+2 ≤ k
    · have cover := cut_full_payment g [u,v] k (by simpa using paid)
      simp [paid,cover]
    · rw [ite_eq_right paid]
      have small : k-baseCost h ≤ 1 := by omega
      have budget : baseCost h+(k-baseCost h) = k := by omega
      exact (scan_packets_exact _ _ (fun p hp =>
        let info := phase_packets_inputs hp
        ⟨info.1,info.2.trans small⟩)).trans (by
          have status := phase_packets_exact g distinct (k-baseCost h)
          change Tie.FixedPoint.within (g,baseCost h+(k-baseCost h)) ↔
            ∃ p ∈ phasePackets g h u v (k-baseCost h), totalSurcharge (Components.split h) p.1 ≤ p.2 at status
          rw [budget] at status
          exact status.symm)
  · rw [ite_eq_right fits] at priced
    simp only [atCut,← show h = drop g [u,v] from rfl,priced,Bool.false_eq_true,false_iff]
    exact fun yes => fits (cut_base_lower yes)

theorem at_cut_nodes (g : Edges) (u v k : Nat) :
    let h := drop g [u,v]
    (atCut g u v k).2 ≤ budgetTreeBound (Components.split h) (slack (h,k))+
      (3*tieTreeBound (Components.split h)+extraPeak (Components.split h)) := by
  dsimp only
  let h := drop g [u,v]
  have start := solve_factored_budget_tree_bound (h,k)
  rw [← funded_prices_nodes] at start
  have priced := funded_prices_spec h k
  change (fundedPrices h k).1 = if baseCost h ≤ k then some _ else none at priced
  by_cases fits : baseCost h ≤ k
  · rw [ite_eq_left fits] at priced
    simp only [atCut,← show h = drop g [u,v] from rfl,priced,priced_total_base]
    by_cases paid : baseCost h+2 ≤ k
    · rw [ite_eq_left paid]
      exact start.trans (Nat.le_add_right ..)
    · rw [ite_eq_right paid]
      have small : k-baseCost h ≤ 1 := by omega
      have count := phase_packets_count g h u v _ small
      have peak := phase_packets_extra_count g h u v _ small
      have nodes := scan_packets_nodes (Components.split h) (phasePackets g h u v _)
        (fun p hp => let info := phase_packets_inputs hp; ⟨info.1,info.2.trans small⟩)
      exact Nat.add_le_add start (nodes.trans (Nat.add_le_add (Nat.mul_le_mul_right _ count)
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (extraPeak (Components.split h)) peak)))
  · rw [ite_eq_right fits] at priced
    simp only [atCut,← show h = drop g [u,v] from rfl,priced]
    exact start.trans (Nat.le_add_right ..)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
