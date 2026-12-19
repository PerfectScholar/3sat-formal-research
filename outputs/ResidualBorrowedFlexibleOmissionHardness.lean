import ResidualBorrowedFlexibleOmission
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernelRealizationBudgetHardness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)
open BudgetHardness (AutoInstance autoEncoding budgetFits rejectingSource)

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def FreeOmission : Set AutoInstance :=
  {x | let o := (GuardImplicationTable.build x.1.1,positive 3)
    let p := Borrowed.prepare (pinned x.1.1 (positive 3)) x.1.2
    ∃ removed : List Key, removed.length ≤ x.2 ∧ FeasibleWithout p o removed}

def raw (x : VertexCoverInstance) : AutoInstance :=
  ((frame x.graph.vertices (simpleEdges x.graph),mixedRows x.graph.vertices),x.k)

theorem raw_equivalence (x : VertexCoverInstance) :
    raw x ∈ FreeOmission ↔ BudgetHardness.autoBaseReduce x ∈ BudgetHardness.AutomaticOmission := by
  let vs := x.graph.vertices
  let arcs := simpleEdges x.graph
  have loop := BudgetHardness.simple_arcs_loopless x.graph
  change (∃ removed : List Key, removed.length ≤ x.k ∧
    FeasibleWithout (prepared vs arcs) (lockedOracle vs arcs) removed) ↔
    (∃ removed : List Key, removed.length ≤ x.k ∧
      ready (oracle vs arcs) (survivorsOf (actualPlans vs arcs) removed) = true)
  apply exists_congr
  intro removed
  exact and_congr_right fun _ => (flexible_omission_exact loop removed).trans
    (automatic_omission_exact loop removed).symm

def reduction (x : VertexCoverInstance) : AutoInstance :=
  if budgetFits x = true then raw x else raw rejectingSource

theorem reduction_exact (x : VertexCoverInstance) :
    reduction x ∈ FreeOmission ↔ x ∈ VertexCover := by
  by_cases budget : budgetFits x = true
  · simp only [reduction,budget,ite_true,raw_equivalence,BudgetHardness.automatic_source_exact,true_and]
  · rw [reduction,ite_eq_right budget,raw_equivalence,BudgetHardness.automatic_source_exact]
    constructor
    · intro yes
      exact (BudgetHardness.rejecting_source_is_no
        ((BudgetHardness.automatic_source_exact rejectingSource).mpr ⟨by decide,yes⟩)).elim
    · intro yes
      exact (budget yes.1).elim

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF

private theorem lock_edges_poly : ComputableInPolyTime lockEdges N Es := by
  let key (offset : Nat) (b : Bool) : ComputableInPolyTime (fun v => (8*v+offset,lock b)) N E :=
    (BudgetHardness.label_poly offset).prod (const (lock b))
  have result := cons' (key 8 false) (cons' (key 10 false)
    (cons' (key 8 true) (cons' (key 9 true) (const (encOut := Es) []))))
  exact result.of_enc_eq fun _ => rfl

attribute [local irreducible] lockEdges negativeRow in
theorem frame_poly :
    ComputableInPolyTime (fun p : List Nat × List Arc => frame p.1 p.2) (encPair V Es) F := by
  let added := flatMapWithInput (f := fun (_ : List Nat × List Arc) (v : Nat) => lockEdges v)
    (fst V Es) (lock_edges_poly.comp (snd (encPair V Es) N))
  exact (listAppend' BudgetHardness.base_poly ((map BudgetHardness.negative_row_poly).comp added)).of_enc_eq
    fun p => by
      change F ((restrictions p.1 p.2 ++ extra p.1).map negativeRow) =
        F ((restrictions p.1 p.2).map negativeRow ++ (extra p.1).map negativeRow)
      rw [List.map_append]

attribute [local irreducible] demand guardRow hostRow in
private theorem mixed_rows_poly : ComputableInPolyTime mixedRows V F := by
  let tags := map (BudgetHardness.guard_poly.comp (BudgetHardness.label_poly 13))
  let guards := cons' (const (guardRow 5)) tags
  let previous := listAppend' (map BudgetHardness.demand_poly) guards
  exact listAppend' (listAppend' previous (const lockRows)) (map BudgetHardness.host_poly)

attribute [local irreducible] frame mixedRows simpleEdges in
private theorem raw_poly : ComputableInPolyTime raw encVertexCoverInstance autoEncoding := by
  have source : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have limit : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph V := by fun_prop
  let vs := inventory.comp source
  let arcs := BudgetHardness.simple_edges_poly.comp source
  exact ((frame_poly.comp (vs.prod arcs)).prod (mixed_rows_poly.comp vs)).prod limit

attribute [local irreducible] budgetFits raw in
theorem reduction_poly : ComputableInPolyTime reduction encVertexCoverInstance autoEncoding :=
  BudgetHardness.budget_fits_poly.ite raw_poly (const (raw rejectingSource))

theorem frame_satisfied (vs : List Nat) (arcs : List Arc) :
    (frame vs arcs).eval BudgetHardness.explicitModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r selected
  obtain ⟨e,read,rfl⟩ := List.mem_map.mp selected
  rcases List.mem_append.mp read with old | added
  · exact (CNF.eval_eq_true_iff ..).mp (BudgetHardness.base_satisfied vs arcs) _
      (List.mem_map_of_mem old)
  · obtain ⟨i,_,b,side⟩ := extra_shape.mp added
    have lockOff : BudgetHardness.explicitModel (lock b) = false := by
      cases b <;> decide
    rcases side with rfl | rfl
    · exact BudgetHardness.negative_satisfied _ (Or.inr lockOff)
    · exact BudgetHardness.negative_satisfied _ (Or.inr lockOff)

private theorem mixed_rows_satisfied (vs : List Nat) : (mixedRows vs).eval BudgetHardness.explicitModel = true := by
  have old := (CNF.eval_eq_true_iff ..).mp (BudgetHardness.mixed_satisfied vs)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r selected
  rcases List.mem_append.mp selected with wide | short
  · rcases List.mem_append.mp wide with former | added
    · exact old r (List.mem_append_left _ former)
    · have guard (z : Nat) : (guardRow z).eval BudgetHardness.explicitModel = true :=
        (Clause.eval_eq_true_iff ..).mpr
          ⟨positive 6,by simp [guardRow],show BudgetHardness.explicitModel 6 = true from by decide⟩
      rcases List.mem_pair.mp added with rfl | rfl
      · exact guard (lock false)
      · exact guard (lock true)
  · exact old r (List.mem_append_right _ short)

private theorem raw_promises (x : VertexCoverInstance) :
    Binary (raw x).1.1 ∧ (pinned (raw x).1.1 (positive 3) ++ (raw x).1.2).Satisfiable := by
  refine ⟨locked_frame_binary _ _,BudgetHardness.explicitModel,?_⟩
  change (pinned (frame x.graph.vertices (simpleEdges x.graph)) (positive 3) ++ mixedRows x.graph.vertices).eval
    BudgetHardness.explicitModel = true
  rw [CNF.eval_append,pinned,CNF.eval_cons,frame_satisfied,mixed_rows_satisfied]
  decide

theorem reduction_promises (x : VertexCoverInstance) :
    Binary (reduction x).1.1 ∧
      (pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2).Satisfiable := by
  unfold reduction
  split
  · exact raw_promises x
  · exact raw_promises rejectingSource

theorem reduction_width_three (x : VertexCoverInstance) :
    ∀ r ∈ pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2, r.length ≤ 3 := by
  have rawWidth (y : VertexCoverInstance) :
      ∀ r ∈ pinned (raw y).1.1 (positive 3) ++ (raw y).1.2, r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with baseOrPin | body
    · rcases List.mem_cons.mp baseOrPin with rfl | inFrame
      · decide
      · exact ((locked_frame_binary _ _) r inFrame).trans (by decide)
    · exact mixed_rows_width_three _ r body
  unfold reduction
  split
  · exact rawWidth x
  · exact rawWidth rejectingSource

theorem free_omission_npHard : NPHard autoEncoding FreeOmission :=
  VertexCover_npHard.trans ⟨reduction,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem P_eq_NP_of_uniform_free_omission (answer : AutoInstance → Bool)
    (time : ComputableInPolyTime answer autoEncoding encBool)
    (correct : ∀ x, Binary x.1.1 →
      (pinned x.1.1 (positive 3) ++ x.1.2).Satisfiable → (answer x = true ↔ x ∈ FreeOmission))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨answer ∘ reduction,time.comp reduction_poly,?_⟩
  intro x
  have promised := reduction_promises x
  exact ((correct (reduction x) promised.1 promised.2).trans (reduction_exact x)).symm

#print axioms raw_equivalence
#print axioms reduction_exact
#print axioms reduction_poly
#print axioms reduction_promises
#print axioms reduction_width_three
#print axioms free_omission_npHard
#print axioms P_eq_NP_of_uniform_free_omission

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Hardness
