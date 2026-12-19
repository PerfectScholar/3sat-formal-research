import ResidualColourPaletteBoundaryGateWitnessTripleEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope Table)
open WitnessPath (Edges)

set_option maxRecDepth 7500
set_option maxHeartbeats 1600000

private def a : Literal Nat := (0,true)
private def b : Literal Nat := (1,true)
private def c : Literal Nat := (2,true)
private def repeatedRows : CNF Nat := [[a,b,c],[a,c,b],[b,a,c]]

private def capTwo (p : Literal Nat) : Candidate := (p,(footprint (repeatedRows,p)).take 2)

theorem three_occurrences_are_necessary :
    host ((a,footprint (repeatedRows,a)),(b,footprint (repeatedRows,b)),(c,footprint (repeatedRows,c))) = true ∧
    host (capTwo a,capTwo b,capTwo c) = false := by
  decide +kernel

private def unrestricted : Mask := (true,true,true)
private def supportA (allow : Bool) : Mask := if allow then unrestricted else missingA
private def supportB (allow : Bool) : Mask := if allow then unrestricted else missingB
private def supportC (allow : Bool) : Mask := if allow then unrestricted else missingC

private def commonBit (p q r : Bool) : Prop :=
  let x := supportA p
  let y := supportB q
  let z := supportC r
  (x.1 && y.1 && z.1) = true ∨ (x.2.1 && y.2.1 && z.2.1) = true ∨
    (x.2.2 && y.2.2 && z.2.2) = true

theorem all_pairs_can_extend_but_one_triple_cannot :
    (∀ p q : Bool,commonBit p q true) ∧ (∀ p r : Bool,commonBit p true r) ∧
      (∀ q r : Bool,commonBit true q r) ∧ ¬ commonBit false false false := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q
    cases p <;> cases q <;> simp [commonBit,supportA,supportB,supportC,unrestricted,missingA,missingB,missingC]
  · intro p r
    cases p <;> cases r <;> simp [commonBit,supportA,supportB,supportC,unrestricted,missingA,missingB,missingC]
  · intro q r
    cases q <;> cases r <;> simp [commonBit,supportA,supportB,supportC,unrestricted,missingA,missingB,missingC]
  · simp [commonBit,supportA,supportB,supportC,missingA,missingB,missingC]

theorem pair_relations_cannot_replace_this_projection :
    ¬ ∃ ab ac bc : Bool → Bool → Prop,∀ p q r : Bool,
      commonBit p q r ↔ ab p q ∧ ac p r ∧ bc q r := by
  rintro ⟨ab,ac,bc,exact⟩
  obtain ⟨p12,p13,p23,absent⟩ := all_pairs_can_extend_but_one_triple_cannot
  have h12 := ((exact false false true).mp (p12 false false)).1
  have h13 := ((exact false true false).mp (p13 false false)).2.1
  have h23 := ((exact true false false).mp (p23 false false)).2.2
  exact absent ((exact false false false).mpr ⟨h12,h13,h23⟩)

private def colorRow (i : Nat) : ChoiceRow := [(3*i,true),(3*i+1,true),(3*i+2,true)]
private def domains : CNF Nat := [colorRow 0,colorRow 1,colorRow 2,colorRow 3]
private def graph : WitnessSparse.Graph := (domains,WitnessSparse.links domains)

private def equalityLink (x y : Nat) : Bool :=
  (x == 1 && y == 2) || (x == 2 && y == 1)

private def permits (repair : Bool) (p q : Literal Nat) : Bool :=
  if p.1 / 3 == q.1 / 3 then p.1 % 3 == q.1 % 3
  else if repair && equalityLink (p.1 / 3) (q.1 / 3) then p.1 % 3 == q.1 % 3
  else p.1 % 3 != q.1 % 3

private def table (repair : Bool) : Table :=
  let letters := WitnessBinary.alphabet domains
  GuardImplicationTable.recordRows letters fun p => letters.filter (permits repair p)

private def pairs (repair : Bool) : Edges := WitnessPath.initial (table repair,domains)

theorem matched_coherence_changes_gate :
    obstruction (pairs false,slots (colorRow 0),WitnessSparse.neighbors (graph,colorRow 0)) = true ∧
    eligible ((pairs false,graph),colorRow 0) = false ∧
    eligible ((pairs true,graph),colorRow 0) = true := by
  decide +kernel

private theorem old_has_no_pivot : WitnessSparse.pick graph = none := by decide +kernel
private theorem repaired_picks_root : pick (pairs true,graph) = some (colorRow 0) := by decide +kernel

theorem coherent_gate_opens_a_degree_three_graph :
    WitnessSparse.pick graph = none ∧ pick (pairs true,graph) = some (colorRow 0) ∧
    (sweep (pairs true,graph)).1 = [] := by
  exact ⟨old_has_no_pivot,repaired_picks_root,by decide +kernel⟩

private def models : CNF Nat := [
  [(0,true),(4,true),(7,true),(11,true)],[(0,true),(5,true),(8,true),(10,true)],
  [(1,true),(3,true),(6,true),(11,true)],[(1,true),(5,true),(8,true),(9,true)],
  [(2,true),(3,true),(6,true),(10,true)],[(2,true),(4,true),(7,true),(9,true)]]

private theorem repaired_model_pairs :
    (models.all fun ps =>
      (domains.all fun r => r.any ps.contains) &&
      (ps.all fun p => ps.all fun q => (pairs true).contains (p,q))) = true := by
  decide +kernel

private theorem repaired_pairs_have_models :
    ((pairs true).all fun e => models.any fun ps => ps.contains e.1 && ps.contains e.2) = true := by
  decide +kernel

private theorem repaired_stable : WitnessPath.step domains (pairs true) = pairs true := by
  apply (WitnessPath.step_fixed_iff ..).mpr
  intro e used r hr
  have inModel := List.all_eq_true.mp repaired_pairs_have_models e used
  obtain ⟨ps,hp,selected⟩ := List.any_eq_true.mp inModel
  have roots := Bool.and_eq_true_iff.mp selected
  have facts := Bool.and_eq_true_iff.mp (List.all_eq_true.mp repaired_model_pairs ps hp)
  obtain ⟨p,pIn,chosen⟩ := List.any_eq_true.mp (List.all_eq_true.mp facts.1 r hr)
  have pair (q : Literal Nat) (picked : ps.contains q = true) : (q,p) ∈ pairs true :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp facts.2 q
      (List.contains_iff_mem.mp picked)) p (List.contains_iff_mem.mp chosen))
  exact ⟨p,pIn,pair e.1 roots.1,pair e.2 roots.2⟩

private theorem repaired_graph : WitnessSparse.graph ((table true,domains),pairs true) = graph := by
  decide +kernel

private theorem repaired_not_killed : WitnessPath.killed (domains,pairs true) = false := by
  decide +kernel

theorem previous_degree_two_entry_waits : WitnessSparse.solve (table true,domains) = none := by
  have stationary : WitnessPath.close (domains,pairs true) = pairs true :=
    Function.iterate_fixed repaired_stable _
  have noStep : WitnessSparse.advance (WitnessSparse.links graph.1,graph) = graph := by
    simp only [WitnessSparse.advance,old_has_no_pivot,Option.elim_none]
  have noSweep : WitnessSparse.sweep graph = graph :=
    Function.iterate_fixed noStep _
  have nonempty : graph.1.isEmpty = false := rfl
  change WitnessSparse.finish ((table true,domains),WitnessPath.close (domains,pairs true)) = none
  rw [stationary]
  unfold WitnessSparse.finish
  rw [ite_eq_right (Bool.eq_false_iff.mp repaired_not_killed),repaired_graph,noSweep,
    ite_eq_right (Bool.eq_false_iff.mp nonempty)]

theorem component_entry_accepts_repair : solve (table true,domains) = some true := by
  have stationary : WitnessPath.close (domains,pairs true) = pairs true :=
    Function.iterate_fixed repaired_stable _
  have empty : (sweep (pairs true,graph)).1.isEmpty = true :=
    List.isEmpty_iff.mpr coherent_gate_opens_a_degree_three_graph.2.2
  change finish ((table true,domains),WitnessPath.close (domains,pairs true)) = some true
  rw [stationary]
  unfold finish
  rw [ite_eq_right (Bool.eq_false_iff.mp repaired_not_killed),repaired_graph,ite_eq_left empty]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple
