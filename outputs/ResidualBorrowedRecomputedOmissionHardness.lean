import ResidualBorrowedRecomputedOmission
import ResidualBorrowedFlexibleOmissionHardness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)
open BudgetHardness (AutoInstance autoEncoding budgetFits rejectingSource)

set_option maxRecDepth 18000
set_option maxHeartbeats 1350000

def RecomputedOmission : Set AutoInstance :=
  {x | ∃ removed : List Key, removed.length ≤ x.2 ∧ After x.1.1 x.1.2 removed}

def replicaCount (vs : List Nat) (k : Nat) : Nat := min vs.length k + 1

def raw (x : VertexCoverInstance) : AutoInstance :=
  let vs := x.graph.vertices
  ((frame vs (simpleEdges x.graph),protectedMixed vs (replicaCount vs x.k)),x.k)

theorem raw_equivalence (x : VertexCoverInstance) (allowed : budgetFits x = true) :
    raw x ∈ RecomputedOmission ↔ BudgetHardness.autoBaseReduce x ∈ BudgetHardness.AutomaticOmission := by
  let vs := x.graph.vertices
  let arcs := simpleEdges x.graph
  have simple := BudgetHardness.simple_arcs_loopless x.graph
  have dedup : x.k ≤ vs.dedup.length := of_decide_eq_true allowed
  have enough : x.k < replicaCount vs x.k := by
    have h := dedup.trans (List.dedup_sublist vs).length_le
    simp [replicaCount,Nat.min_eq_right h]
  change (∃ removed : List Key, removed.length ≤ x.k ∧
    After (frame vs arcs) (protectedMixed vs (replicaCount vs x.k)) removed) ↔
    (∃ removed : List Key, removed.length ≤ x.k ∧
      ready (oracle vs arcs) (survivorsOf (actualPlans vs arcs) removed) = true)
  rw [rebudget_exact simple enough]
  apply exists_congr
  intro removed
  exact and_congr_right fun _ => (automatic_omission_exact simple removed).symm

def reduction (x : VertexCoverInstance) : AutoInstance :=
  if budgetFits x = true then raw x else raw rejectingSource

theorem reduction_exact (x : VertexCoverInstance) :
    reduction x ∈ RecomputedOmission ↔ x ∈ VertexCover := by
  by_cases budget : budgetFits x = true
  · rw [reduction,ite_eq_left budget,raw_equivalence x budget,BudgetHardness.automatic_source_exact]
    exact ⟨fun yes => ⟨budget,yes⟩,And.right⟩
  · rw [reduction,ite_eq_right budget,raw_equivalence rejectingSource (by decide),
      BudgetHardness.automatic_source_exact]
    constructor
    · intro yes
      exact (BudgetHardness.rejecting_source_is_no
        ((BudgetHardness.automatic_source_exact rejectingSource).mpr ⟨by decide,yes⟩)).elim
    · intro yes
      exact (budget yes.1).elim

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := BatchBinary.encLit
private abbrev F := encCNF

theorem count_poly : ComputableInPolyTime (fun p : List Nat × Nat => replicaCount p.1 p.2)
    (encPair V N) U :=
  unary_add' (binary_min_unary' ((length_list N).comp (fst V N)) (snd V N)) (const 1)

private theorem probe_poly : ComputableInPolyTime (fun p : Nat × Nat => probe p.1 p.2) E BatchBinary.encRow := by
  have head : ComputableInPolyTime (fun p : Nat × Nat => positive p.1) E L :=
    (fst N N).prod (const true)
  have tail : ComputableInPolyTime (fun p : Nat × Nat => positive (pad p.2)) E L :=
    ((BudgetHardness.label_poly 22).comp (snd N N)).prod (const true)
  exact cons' head (cons' (const (positive 6)) (cons' tail (const [])))

attribute [local irreducible] probe in
private theorem copies_poly : ComputableInPolyTime (fun p : Nat × Nat => copies p.1 p.2) (encPair U N) F := by
  have indices : ComputableInPolyTime (fun p : Nat × Nat => List.range p.1) (encPair U N) V :=
    (((map unary_to_binary).comp ComputableInPolyTime.range).comp (fst U N)).of_enc_eq fun _ => by simp
  let query := (fst (encPair U N) N).snd'.prod (snd (encPair U N) N)
  let row : (Nat × Nat) → Nat → Clause Nat := fun p j => probe p.2 j
  have render : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => row p.1 p.2)
      (encPair (encPair U N) N) BatchBinary.encRow := probe_poly.comp query
  exact mapWithInput (f := row) indices render

private theorem guard_heads_poly : ComputableInPolyTime guardHeads V V :=
  cons' (const 5) (listAppend' (map (BudgetHardness.label_poly 13)) (const [lock false,lock true]))

attribute [local irreducible] copies guardHeads demand hostRow in
private theorem protected_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => protectedMixed p.1 p.2) (encPair V U) F := by
  let vertices := fst V U
  let heads := guard_heads_poly.comp vertices
  let query := (fst (encPair V U) N).snd'.prod (snd (encPair V U) N)
  let family : (List Nat × Nat) → Nat → CNF Nat := fun p z => copies p.2 z
  have render : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => family p.1 p.2)
      (encPair (encPair V U) N) F := copies_poly.comp query
  let replicaRows := flatMapWithInput (f := family) heads render
  exact listAppend' (listAppend' ((map BudgetHardness.demand_poly).comp vertices) replicaRows)
    ((map BudgetHardness.host_poly).comp vertices)

attribute [local irreducible] frame protectedMixed simpleEdges replicaCount in
theorem raw_poly : ComputableInPolyTime raw encVertexCoverInstance autoEncoding := by
  have source : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have limit : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph V := by fun_prop
  let vs := inventory.comp source
  let arcs := BudgetHardness.simple_edges_poly.comp source
  let guardCount := count_poly.comp (vs.prod limit)
  exact ((Flexible.Hardness.frame_poly.comp (vs.prod arcs)).prod
    (protected_poly.comp (vs.prod guardCount))).prod limit

attribute [local irreducible] budgetFits raw in
theorem reduction_poly : ComputableInPolyTime reduction encVertexCoverInstance autoEncoding :=
  BudgetHardness.budget_fits_poly.ite raw_poly (const (raw rejectingSource))

theorem protected_satisfied (vs : List Nat) (count : Nat) :
    (protectedMixed vs count).eval BudgetHardness.explicitModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row used
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases List.mem_append.mp used with long | short
  · rcases protected_shape long with ⟨i,_,rfl⟩ | ⟨z,_,j,_,rfl⟩
    · exact ⟨positive (quiet i),by simp [demand],by simp [BudgetHardness.explicitModel,quiet,positive]⟩
    · exact ⟨positive 6,by simp [probe],show BudgetHardness.explicitModel 6 = true from by decide⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp short
    exact ⟨positive (otherHost i),by simp [hostRow],by simp [BudgetHardness.explicitModel,otherHost,positive]⟩

theorem reduction_promises (x : VertexCoverInstance) :
    Binary (reduction x).1.1 ∧
      (pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2).Satisfiable := by
  have rawPromises (y : VertexCoverInstance) :
      Binary (raw y).1.1 ∧ (pinned (raw y).1.1 (positive 3) ++ (raw y).1.2).Satisfiable := by
    refine ⟨locked_frame_binary _ _,BudgetHardness.explicitModel,?_⟩
    let vs := y.graph.vertices
    change (pinned (frame vs (simpleEdges y.graph)) (positive 3) ++
      protectedMixed vs (replicaCount vs y.k)).eval BudgetHardness.explicitModel = true
    rw [CNF.eval_append,pinned,CNF.eval_cons,Flexible.Hardness.frame_satisfied,protected_satisfied]
    decide
  unfold reduction
  split
  · exact rawPromises x
  · exact rawPromises rejectingSource

theorem reduction_width_three (x : VertexCoverInstance) :
    ∀ r ∈ pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2, r.length ≤ 3 := by
  have rawWidth (y : VertexCoverInstance) :
      ∀ r ∈ pinned (raw y).1.1 (positive 3) ++ (raw y).1.2, r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with frameOrPin | body
    · rcases List.mem_cons.mp frameOrPin with rfl | included
      · decide
      · exact ((locked_frame_binary _ _) r included).trans (by decide)
    · rcases List.mem_append.mp body with long | short
      · rcases protected_shape long with ⟨i,_,rfl⟩ | ⟨z,_,j,_,rfl⟩ <;> exact Nat.le_refl 3
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp short
        exact Nat.le_succ 2
  unfold reduction
  split
  · exact rawWidth x
  · exact rawWidth rejectingSource

theorem recomputed_omission_npHard : NPHard autoEncoding RecomputedOmission :=
  VertexCover_npHard.trans ⟨reduction,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem P_eq_NP_of_uniform_recomputed_omission (answer : AutoInstance → Bool)
    (time : ComputableInPolyTime answer autoEncoding encBool)
    (correct : ∀ x, Binary x.1.1 →
      (pinned x.1.1 (positive 3) ++ x.1.2).Satisfiable → (answer x = true ↔ x ∈ RecomputedOmission))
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
#print axioms recomputed_omission_npHard
#print axioms P_eq_NP_of_uniform_recomputed_omission

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.Hardness
