import ResidualConditionalHornRegionalDecision
import ResidualConditionalHornTwoPinsControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions boundary)

set_option maxRecDepth 24500
set_option maxHeartbeats 11000000

def copy (shift : Nat) : Rows :=
  CNF.relabel (fun v => v + shift) ConditionalHornPairs.Controls.switch

def connected (east : Bool) : Rows :=
  copy 0 ++ copy 3 ++ copy 6 ++
    [[(0,true)],[(1,true)],[(3,east)],[(2,true),(5,true)],[(5,true),(8,true)]]

theorem absorption_reduces_boundary_width :
    (partition (connected false)).1 = [[(2,true),(5,true)],[(5,true),(8,true)]] ∧
    SourceTorso.compile (connected false) = none ∧
    (regions (partition (connected false)).2).length = 3 ∧
    localQueries (partition (connected false)) = 6 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem linked_packets_sat_and_unsat :
    run (connected false) = some true ∧ run (connected true) = some false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

private theorem copy_names {n : Nat} {r : Row} (row : r ∈ copy n) {l : Lit} (used : l ∈ r) :
    n ≤ l.1 ∧ l.1 < n + 3 := by
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp row
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
  have small : ∀ r ∈ ConditionalHornPairs.Controls.switch, ∀ l ∈ r,l.1 < 3 := by decide +kernel
  have bound := small old seen a ha
  change n ≤ a.1 + n ∧ a.1 + n < n + 3
  omega

private theorem restriction_keeps {f : Rows} {r : Row} (row : r ∈ f) (v : Nat) (b : Bool)
    (clear : ∀ l ∈ r,l.1 ≠ v) : r ∈ f.restrict v b := by
  apply CNF.mem_restrict.mpr
  refine ⟨r,row,fun found => clear (v,b) found rfl,?_⟩
  apply List.filter_eq_self.mpr
  intro l hl
  exact decide_eq_true (fun equal => clear l hl (congrArg Prod.fst equal))

private theorem copied_pairs {g : Rows} {n : Nat} (used : copy n ⊆ g) (a b : Bool) :
    [(0+n,a),(1+n,b)] ∈ Orientation.checks g := by
  have source : [(0,a),(1,b),(2,a)] ∈ ConditionalHornPairs.Controls.switch := by
    cases a <;> cases b <;> decide
  have row : [(0+n,a),(1+n,b),(2+n,a)] ∈ copy n := List.mem_map_of_mem source
  apply List.mem_flatMap.mpr
  refine ⟨_,used row,?_⟩
  have checks := emit_checks ([(0+n,a),(1+n,b),(2+n,a)] : Row) (by simp)
  rw [← checks]
  exact List.mem_cons_self

private theorem copied_conflict {g : Rows} {n : Nat} (used : copy n ⊆ g) : ¬ Orientation.Renamable g := by
  rintro ⟨mask,renamed⟩
  have board := (Orientation.checks_exact mask g).mpr renamed
  have pair := copied_pairs used (!(mask (0+n))) (!(mask (1+n)))
  have yes := (CNF.eval_eq_true_iff ..).mp board _ pair
  change ((mask (0+n) == !(mask (0+n))) || ((mask (1+n) == !(mask (1+n))) || false)) = true at yes
  cases a : mask (0+n) <;> cases b : mask (1+n) <;> simp_all

theorem two_global_pins_leave_a_switch (east : Bool) (u v : Nat) (a b : Bool) :
    ¬ Orientation.Renamable (((connected east).restrict u a).restrict v b) := by
  have rem : ∃ n, (n = 0 ∨ n = 3 ∨ n = 6) ∧ (u < n ∨ n + 3 ≤ u) ∧ (v < n ∨ n + 3 ≤ v) := by
    by_cases first : u < 3 ∨ v < 3
    · by_cases second : (3 ≤ u ∧ u < 6) ∨ (3 ≤ v ∧ v < 6)
      · exact ⟨6,.inr (.inr rfl),by omega,by omega⟩
      · exact ⟨3,.inr (.inl rfl),by omega,by omega⟩
    · exact ⟨0,.inl rfl,by omega,by omega⟩
  obtain ⟨n,inCopy,offU,offV⟩ := rem
  apply copied_conflict (n := n)
  intro r row
  have whole : r ∈ connected east := by
    rcases inCopy with rfl | rfl | rfl <;> simp only [connected,List.mem_append] <;> tauto
  have bound (l : Lit) (inRow : l ∈ r) := copy_names row inRow
  exact restriction_keeps (restriction_keeps whole u a (fun l hl hit => by
    have range := bound l hl
    omega)) v b (fun l hl hit => by
      have range := bound l hl
      omega)

def deeperPacket : Rows := copy 0 ++ copy 3 ++ [[(2,true),(5,true),(6,true)]]

theorem local_packet_uses_two_steps :
    Orientation.decideHorn (deeperPacket.restrict 6 false) = none ∧
    decideSplit (deeperPacket.restrict 6 false) = none ∧
    localPacket deeperPacket [6] = some [] := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def wideCut : Rows := copy 0 ++ [[(0,true),(10,true)],[(1,true),(11,true)],[(2,true),(12,true)]]

theorem three_live_ports_are_retained :
    (partition wideCut).1 = [[(0,true),(10,true)],[(1,true),(11,true)],[(2,true),(12,true)]] ∧
    run wideCut = none := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem empty_clause_is_retained : run [[]] = some false := by decide +kernel

#print axioms empty_clause_is_retained
#print axioms absorption_reduces_boundary_width
#print axioms linked_packets_sat_and_unsat
#print axioms two_global_pins_leave_a_switch
#print axioms local_packet_uses_two_steps
#print axioms three_live_ports_are_retained

end CanonicalResidual.ConditionalHornPairs.Regional.Controls
