import ResidualImplicationIntersectionSweep
import ResidualTerminalCertificates
import ResidualTerminalWitnessData

/-! Verify the ternary fixed point by countermodels, without running the binary solver. -/
namespace CanonicalResidual.TerminalWitness

open Cslib.Logic.PL TerminalCertificate

def bits (packed : Nat) (v : Nat) : Bool := packed.testBit v

def verify (c : PairCertificate) : Bool :=
  let p := (fixture,c.ends)
  majorityCheck (JointPivot.pool p) (bits c.a) (bits c.b) (bits c.c) &&
    missesCheck p 7 (c.missed.map bits)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certified : certificates.all verify = true := by decide

private theorem covers_pairs :
    (TwoTerminal.endpointPairs fixture.distinctVars).all (fun e =>
      (e.1 == e.2) || certificates.any (fun c => c.ends == e)) = true := by
  decide

private theorem matching_certificate {e : Nat × Nat}
    (member : e ∈ TwoTerminal.endpointPairs fixture.distinctVars) (apart : e.1 ≠ e.2) :
    ∃ c ∈ certificates, c.ends = e := by
  have covered := List.all_eq_true.mp covers_pairs e member
  rw [Bool.or_eq_true] at covered
  rcases covered with same | has
  · exact (apart (beq_iff_eq.mp same)).elim
  · obtain ⟨c,hc,w⟩ := List.any_eq_true.mp has
    exact ⟨c,hc,beq_iff_eq.mp w⟩

theorem pair_margin {e : Nat × Nat} (member : e ∈ TwoTerminal.endpointPairs fixture.distinctVars)
    (apart : e.1 ≠ e.2) :
    (PairProjection.localRows (fixture,e)).length + 7 ≤ JointPhaseHullPivot.cost (fixture,e) := by
  obtain ⟨c,hc,same⟩ := matching_certificate member apart
  have yes := List.all_eq_true.mp certified c hc
  simp only [verify,Bool.and_eq_true] at yes
  have bound := actual_cost_lower yes.1 yes.2
  rw [same] at bound
  exact bound

theorem pair_no_binary {e : Nat × Nat} (member : e ∈ TwoTerminal.endpointPairs fixture.distinctVars)
    (apart : e.1 ≠ e.2) :
    ¬ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧ ∀ a : Nat → Bool, g.eval a = true ↔
        ∃ f ∈ JointPivot.pool (fixture,e), f.eval a = true := by
  obtain ⟨c,hc,same⟩ := matching_certificate member apart
  have yes := List.all_eq_true.mp certified c hc
  simp only [verify,Bool.and_eq_true] at yes
  exact same ▸ no_binary_representation yes.1

theorem no_pair : JointPhaseSelection.pickPair fixture = none := by
  apply List.find?_eq_none.mpr
  intro e he yes
  simp only [JointPhaseSelection.testPair,Bool.and_eq_true,bne_iff_ne] at yes
  have min := pair_margin he yes.1
  have max : JointPhaseHullPivot.cost (fixture,e) ≤ (PairProjection.localRows (fixture,e)).length :=
    of_decide_eq_true yes.2
  omega

theorem no_single : WidthFreePivot.pick fixture = none := by decide

theorem all_ternary : ∀ r ∈ fixture, r.length = 3 := by
  intro r hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem no_implications : ImplicationDiscovery.read fixture = [] := by decide

theorem unchanged : ImplicationIntersection.Sweep.prepare fixture = fixture :=
  ImplicationIntersection.Sweep.prepare_eq_of_no_edges no_implications ⟨no_single,no_pair⟩

theorem fixture_sat : fixture.Satisfiable := ⟨bits 4,by decide⟩

theorem fixed_ternary_example :
    fixture.length = 28 ∧ (∀ r ∈ fixture, r.length = 3) ∧ fixture.Satisfiable ∧
      ImplicationIntersection.Sweep.prepare fixture = fixture :=
  ⟨rfl,all_ternary,fixture_sat,unchanged⟩

end CanonicalResidual.TerminalWitness

#print axioms CanonicalResidual.TerminalWitness.pair_margin
#print axioms CanonicalResidual.TerminalWitness.pair_no_binary
#print axioms CanonicalResidual.TerminalWitness.fixed_ternary_example
