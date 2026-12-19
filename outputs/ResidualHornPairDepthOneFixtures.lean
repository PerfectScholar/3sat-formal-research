import ResidualHornPairDepthOneNative
import ResidualHornPairLinearFixtures
import ResidualHornPairNearby
import ResidualHornPairDepthOneSaturation

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL

private def cycle (a b : Bool) (start : Nat) : CNF Nat :=
  (List.range 6).map (fun i =>
    [if i % 2 = 0 then (0,!a) else (1,!b),(start+i,false),(start+(i+1)%6,true)]) ++
  [[(start,true),(start+2,true),(start+4,true)],
   [(start+1,false),(start+3,false),(start+5,false)]]

def demo : CNF Nat := cycle false true 2 ++ cycle true false 8

theorem demo_linear : LinearThree demo := by
  unfold LinearThree
  decide +kernel

theorem demo_both_equal_values (b : Bool) :
    ∃ a : Nat → Bool, demo.eval a = true ∧ a 0 = b ∧ a 1 = b := by
  cases b
  · exact ⟨fun v => ([2,3,8] : List Nat).contains v,by decide +kernel⟩
  · exact ⟨fun v => ([0,1,2,8,9] : List Nat).contains v,by decide +kernel⟩

theorem demo_strict_depth :
    detectsAt 0 demo (0,1,false) = false ∧ detectsAt 1 demo (0,1,false) = true := by
  exact ⟨linear_detects_false demo_linear _,by decide +kernel⟩

theorem demo_forces_pair {a : Nat → Bool} (model : demo.eval a = true) : a 0 = a 1 := by
  have agreement := detectsAt_sound demo_strict_depth.2 model
  change (a 0 ^^ a 1) = false at agreement
  cases h0 : a 0 <;> cases h1 : a 1 <;> simp_all

private def measured (f : CNF Nat) (e : ParityReach.Edge) (b : Bool) : Nat × Nat :=
  let g := (badPhase f e b).unitPropagate
  (g.distinctVars.length,(splitCandidates g).length)

#guard measured demo (0,1,false) false == (12,6)
#guard measured demo (0,1,false) true == (12,6)
#guard (evidenceOne demo).contains (0,1,false)
#guard measured exampleSat (1,38,false) false == (36,1)
#guard measured exampleSat (1,38,false) true == (36,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem older_phase_has_no_candidates :
    splitCandidates ((badPhase exampleSat (1,38,false) true).unitPropagate) = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem older_forced_pair_still_missed : detectsOne exampleSat (1,38,false) = false := by
  decide +kernel

private def joinName (v : Nat) : Nat := if v = 0 then 1 else v + 13

private def chain : CNF Nat := demo ++ demo.relabel joinName

theorem chain_linear : LinearThree chain := by
  unfold LinearThree
  decide +kernel

theorem chain_satisfiable : chain.Satisfiable :=
  ⟨fun v => ([2,3,8,15,16,21] : List Nat).contains v,by decide +kernel⟩

theorem chain_forces_endpoints {a : Nat → Bool} (model : chain.eval a = true) : a 0 = a 14 := by
  have both : demo.eval a = true ∧ (demo.relabel joinName).eval a = true := by
    simpa only [chain,CNF.eval_append,Bool.and_eq_true] using model
  have second := both.2
  rw [CNF.eval_relabel] at second
  exact (demo_forces_pair both.1).trans (demo_forces_pair second)

theorem chain_endpoints_undetected : detectsAt 1 chain (0,14,false) = false := by
  have far : nearbyCheck chain 0 14 = false := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro hit
  have close := nearbyCheck_iff.mpr (depth_one_pair_nearby chain_linear hit)
  rw [far] at close
  cases close

#guard (evidenceOne chain).contains (0,1,false) && (evidenceOne chain).contains (1,14,false)

private theorem chainLocal (u v : Nat)
    (left : u ∈ chain.vars) (right : v ∈ chain.vars) (lt : u < v)
    (close : nearbyCheck chain u v = true) (hit : detectsOne chain (u,v,false) = true) :
    (u,v,false) ∈ nearbyEvidence chain :=
  List.mem_filter.mpr ⟨nearbyPairs_iff.mpr ⟨left,right,lt,nearbyCheck_iff.mp close⟩,hit⟩

theorem chain_merged_in_local_batch :
    representative chain (nearbyEvidence chain) 0 = representative chain (nearbyEvidence chain) 14 := by
  have first : (0,1,false) ∈ nearbyEvidence chain :=
    chainLocal 0 1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have last : (1,14,false) ∈ nearbyEvidence chain :=
    chainLocal 1 14 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (same_representative first (nearbyEvidence_live first).1).trans
    (same_representative last (nearbyEvidence_live last).1)

private def blocks : CNF Nat := (List.range 4).flatMap fun i => demo.relabel (fun v => v+14*i)

#guard ((nearbyPairs chain).length,(pairs chain.distinctVars).length) == (652,702)
#guard ((nearbyPairs blocks).length,(pairs blocks.distinctVars).length) == (728,3080)
#guard ((runOne chain).numVars,(runOne chain).length) == (25,32)
#guard (runOne chain) == (nextWith depthOneEdges (chain,false)).1
#guard runOne exampleSat == exampleSat

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.demo_strict_depth
#print axioms CanonicalResidual.HornPair.demo_forces_pair
#print axioms CanonicalResidual.HornPair.older_forced_pair_still_missed
#print axioms CanonicalResidual.HornPair.chain_endpoints_undetected
#print axioms CanonicalResidual.HornPair.chain_merged_in_local_batch
