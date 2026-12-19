import ResidualColourPaletteBoundaryGateWitnessDominanceBlockersNative
import ResidualColourPaletteBoundaryGateWitnessDominanceClosureControls
import ResidualColourPaletteBoundaryGateWitnessDominanceClosureChain

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

theorem ready_survives {book : Book} {live : Clause Nat} {p : Arrow}
    (hit : p ∈ ready book) (hy : p.1 ∈ live) (hx : p.2 ∈ live) :
    p ∈ ready (restrict live book) := by
  obtain ⟨⟨q,bs⟩,found,rfl⟩ := List.mem_map.mp hit
  obtain ⟨had,none⟩ := List.mem_filter.mp found
  obtain rfl := List.isEmpty_iff.mp none
  have stays : (q,[]) ∈ restrict live book := by
    apply List.mem_map.mpr
    refine ⟨(q,[]),List.mem_filter.mpr ⟨had,?_⟩,rfl⟩
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hy,List.contains_iff_mem.mpr hx⟩
  exact List.mem_map.mpr ⟨(q,[]),List.mem_filter.mpr ⟨stays,rfl⟩,rfl⟩

theorem new_ready_loses_its_last_blocker {book : Book} {live : Clause Nat} {p : Arrow}
    (wentLive : p ∈ ready (restrict live book)) (notReady : p ∉ ready book) :
    ∃ bs, (p,bs) ∈ book ∧ bs ≠ [] ∧ ∀ t ∈ bs,t ∉ live := by
  obtain ⟨⟨q,now⟩,found,rfl⟩ := List.mem_map.mp wentLive
  obtain ⟨stays,none⟩ := List.mem_filter.mp found
  obtain rfl := List.isEmpty_iff.mp none
  obtain ⟨⟨prior,bs⟩,found,same⟩ := List.mem_map.mp stays
  have had := (List.mem_filter.mp found).1
  obtain ⟨rfl,empty⟩ := Prod.mk.inj same
  have nonempty : bs ≠ [] := by
    rintro rfl
    exact notReady (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨had,rfl⟩,rfl⟩)
  refine ⟨bs,had,nonempty,fun l on both => ?_⟩
  have present := List.mem_filter.mpr ⟨on,List.contains_iff_mem.mpr both⟩
  change bs.filter live.contains = [] at empty
  rw [empty] at present
  exact List.not_mem_nil present

private abbrev sample := Closure.Controls.query
private abbrev replacement : Arrow := ((1,true),(3,true))

theorem original_blocker :
    (record sample.1 (alphabet Closure.Controls.originalRows) replacement).2 = [(7,true)] := by
  decide +kernel

theorem blocker_removed :
    (restrictRecord (alphabet Closure.Controls.firstRows) (replacement,[(7,true)])).2 = [] := by
  decide

theorem retained_pair :
    replacement.1 ∈ alphabet Closure.Controls.firstRows ∧
    replacement.2 ∈ alphabet Closure.Controls.firstRows := by decide

theorem first_cache_updates :
    let first := (tick true) (start true sample)
    (replacement,[]) ∈ first.2 := by
  have original : replacement ∈ candidates sample.2 := by
    rw [Closure.Controls.input_rows]
    decide
  have atStart : (replacement,[(7,true)]) ∈ prepare sample := by
    have saved : record sample.1 (alphabet sample.2) replacement ∈ prepare sample :=
      List.mem_map_of_mem original
    rw [Closure.Controls.input_rows] at saved
    change (replacement,(record sample.1 (alphabet Closure.Controls.originalRows) replacement).2) ∈
      prepare (sample.1,Closure.Controls.originalRows) at saved
    rw [original_blocker] at saved
    simpa only [← Closure.Controls.input_rows] using saved
  have notYet : (Closure.initial true sample.2).2 = false := by
    rw [Closure.Controls.input_rows]
    decide
  have next : project (prepare sample) (Closure.initial true sample.2).1 =
      Closure.Controls.firstRows :=
    (project_eq (prepare_correct sample.1 sample.2)).trans Closure.Controls.one_round_rows
  simp only [tick,start,notYet,Bool.false_eq_true,ite_false,next,restrict,List.mem_map]
  refine ⟨(replacement,[(7,true)]), List.mem_filter.mpr ⟨atStart,?_⟩,?_⟩
  · rw [Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem]
    exact retained_pair
  · exact Prod.ext rfl blocker_removed

theorem cached_second_tick :
    ((tick true)^[2] (start true sample)).1 = (Closure.Controls.secondRows,true) := by
  rw [(iteration_correct true sample 2).2]
  exact Closure.Controls.binary_after_two_ticks

theorem actual_entry : run Closure.Controls.source = some true := by
  rw [run_eq]
  exact Closure.Controls.actual_entry

theorem chain_cached_stages (n i : Nat) (within : i ≤ n+1) :
    ((tick false)^[i] (start false (Closure.Chain.oracle n,Closure.Chain.rows n 0))).1.1 =
      Closure.Chain.rows n i := by
  rw [show ((tick false)^[i] (start false (Closure.Chain.oracle n,Closure.Chain.rows n 0))).1 =
      _ from (iteration_correct false _ i).2]
  rcases (Closure.tick_rounds_compare (Closure.Chain.oracle n,false) (Closure.Chain.rows n 0) i).2
      with impossible | same
  · exact (Bool.false_ne_true impossible.1).elim
  · exact same.trans (Closure.Chain.chain_rounds n i within)

theorem chain_already_binary (n : Nat) :
    execute true (Closure.Chain.oracle n,Closure.Chain.rows n 0) = Closure.Chain.rows n 0 := by
  rw [execute_eq]
  exact Closure.Chain.chain_binary_stops_before_contraction n

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.Controls
