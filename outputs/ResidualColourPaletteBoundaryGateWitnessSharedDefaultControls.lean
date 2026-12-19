import ResidualColourPaletteBoundaryGateWitnessSharedDefault

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Table Scope)
open WitnessPath (Edges)

set_option maxRecDepth 7500
set_option maxHeartbeats 1650000

private def atom (n : Nat) : Literal Nat := (n,true)
private def domain (i : Nat) : ChoiceRow := [atom (3*i),atom (3*i+1),atom (3*i+2)]
private def domains : CNF Nat := [domain 0,domain 1,domain 2,domain 3]

private def models : CNF Nat := [
  [atom 0,atom 3,atom 6,atom 9], [atom 2,atom 3,atom 7,atom 10], [atom 1,atom 4,atom 8,atom 9],
  [atom 2,atom 4,atom 6,atom 11], [atom 0,atom 5,atom 8,atom 10]]

private def table : Table :=
  let letters := WitnessBinary.alphabet domains
  GuardImplicationTable.recordRows letters fun p => letters.filter fun q =>
    models.any fun ps => ps.contains p && ps.contains q

private def pairs : Edges := WitnessPath.initial (table,domains)
private def graph : WitnessSparse.Graph := (domains,WitnessSparse.links domains)

private theorem pairs_in_models :
    (pairs.all fun e => models.any fun ps => ps.contains e.1 && ps.contains e.2) = true := by
  decide +kernel

private theorem models_support_pairs :
    (models.all fun ps =>
      (domains.all fun r => r.any ps.contains) && (ps.all fun p => ps.all fun q => pairs.contains (p,q))) = true := by
  decide +kernel

private theorem stable : WitnessPath.step domains pairs = pairs := by
  apply (WitnessPath.step_fixed_iff ..).mpr
  intro e he r hr
  obtain ⟨ps,model,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp pairs_in_models e he)
  have selected := Bool.and_eq_true_iff.mp hs
  have properties := Bool.and_eq_true_iff.mp (List.all_eq_true.mp models_support_pairs ps model)
  obtain ⟨p,hp,used⟩ := List.any_eq_true.mp (List.all_eq_true.mp properties.1 r hr)
  have link {q : Literal Nat} (hq : ps.contains q = true) : (q,p) ∈ pairs :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp properties.2 q
      (List.contains_iff_mem.mp hq)) p (List.contains_iff_mem.mp used))
  exact ⟨p,hp,link selected.1,link selected.2⟩

private theorem same_graph : WitnessSparse.graph ((table,domains),pairs) = graph := by decide +kernel
private theorem not_killed : WitnessPath.killed (domains,pairs) = false := by decide +kernel
private theorem no_pivot : WitnessTriple.pick (pairs,graph) = none := by decide +kernel

theorem triple_entry_stalls : WitnessTriple.solve (table,domains) = none := by
  have stationary : WitnessPath.close (domains,pairs) = pairs := Function.iterate_fixed stable _
  have noStep : WitnessTriple.advance ((pairs,WitnessSparse.links graph.1),graph) = graph := by
    simp only [WitnessTriple.advance,no_pivot,Option.elim_none]
  have noSweep : WitnessTriple.sweep (pairs,graph) = graph := Function.iterate_fixed noStep _
  have nonempty : graph.1.isEmpty = false := rfl
  change WitnessTriple.finish ((table,domains),WitnessPath.close (domains,pairs)) = none
  rw [stationary]
  unfold WitnessTriple.finish
  rw [ite_eq_right (Bool.eq_false_iff.mp not_killed),same_graph,noSweep,
    ite_eq_right (Bool.eq_false_iff.mp nonempty)]

private def emptyPlan : Plan := ([],[(domain 0,atom 0),(domain 1,atom 3),(domain 2,atom 6),(domain 3,atom 9)])

theorem shared_default_accepts_stalled_component : discover (table,domains) = some emptyPlan ∧
    solve (table,domains) = some true := by
  have found : discover (table,domains) = some emptyPlan := by decide +kernel
  have narrow : WitnessBinary.fits domains = false := by decide +kernel
  have off : binary (table,offRows (domains,emptyPlan.1)) = true := by decide +kernel
  have result : resolve ((table,domains),emptyPlan) = true := by
    rw [resolve,Bool.or_eq_true]
    exact Or.inl off
  exact ⟨found,by simp only [solve,narrow,Bool.false_eq_true,ite_false,found,Option.map_some,result]⟩

private def guardRow : ChoiceRow := [atom 0,atom 1]
private def leftRow : ChoiceRow := [atom 2,atom 3,atom 4]
private def rightRow : ChoiceRow := [atom 5,atom 6,atom 7]
private def guardRows (active : Bool) : CNF Nat :=
  [guardRow,[atom (if active then 0 else 1)],leftRow,rightRow]
private def sharedPlan : Plan := ([atom 0],[(leftRow,atom 2),(rightRow,atom 5)])

private def permitted (alternates defaults : Bool) (p q : Literal Nat) : Bool :=
  let a := p.1
  let b := q.1
  let shared := !((a == 0 && (b == 2 || b == 5)) || (b == 0 && (a == 2 || a == 5)))
  let cross := (a ≥ 2 && a < 5 && b ≥ 5) || (b ≥ 2 && b < 5 && a ≥ 5)
  let atDefault := (a == 2 || a == 5) && (b == 2 || b == 5)
  let atAlternate := !(a == 2 || a == 5 || b == 2 || b == 5)
  shared && (!cross || (defaults && atDefault) || (alternates && atAlternate))

private def guarded (active alternates defaults : Bool) : Scope :=
  let letters := WitnessBinary.alphabet (guardRows active)
  (GuardImplicationTable.recordRows letters fun p => letters.filter (permitted alternates defaults p),guardRows active)

private def branchBits (s : Scope) : Bool × Bool :=
  (binary (s.1,offRows (s.2,sharedPlan.1)),binary (s.1,onRows (s.2,sharedPlan.2)))

theorem same_nonempty_blocker_requires_both_branches :
    discover (guarded false false true) = some sharedPlan ∧
      discover (guarded true true true) = some sharedPlan ∧
      branchBits (guarded false false true) = (true,false) ∧
      branchBits (guarded true true true) = (false,true) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem shared_default_refutes_when_both_branches_fail :
    discover (guarded true false true) = some sharedPlan ∧ solve (guarded true false true) = some false := by
  have found : discover (guarded true false true) = some sharedPlan := by decide +kernel
  have narrow : WitnessBinary.fits (guarded true false true).2 = false := by decide +kernel
  have bits : branchBits (guarded true false true) = (false,false) := by decide +kernel
  have result : resolve (guarded true false true,sharedPlan) = false := by
    change ((branchBits (guarded true false true)).1 || (branchBits (guarded true false true)).2) = false
    rw [bits]
    rfl
  exact ⟨found,by simp only [solve,narrow,Bool.false_eq_true,ite_false,found,Option.map_some,result]⟩

theorem agreement_of_blockers_alone_does_not_certify_the_lift :
    (let s := guarded false false false
      let base := (s.1,WitnessBinary.alphabet (thin s.2))
      (sharedPlan.2.all fun e => valid ((base,sharedPlan.1),e)) = true ∧
        branchBits s = (true,false) ∧ discover s = none) ∧
      ¬ WitnessSplit.Covered (guarded false false false).1 (guarded false false false).2 := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨ps,_,clique,covers⟩
  obtain ⟨p,hp,chosen⟩ := covers leftRow (by decide +kernel)
  obtain ⟨q,hq,chosen'⟩ := covers rightRow (by decide +kernel)
  have absent : (leftRow.all fun p => rightRow.all fun q =>
    !Support.allowedPair (guarded false false false).1 p q) = true := by decide +kernel
  have no := List.all_eq_true.mp (List.all_eq_true.mp absent p hp) q hq
  have yes := (Witness.clique_exact _).mp clique p chosen q chosen'
  simp only [yes,Bool.not_true,Bool.false_eq_true] at no

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault
