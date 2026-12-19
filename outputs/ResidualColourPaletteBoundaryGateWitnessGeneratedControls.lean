import ResidualColourPaletteBoundaryGateWitnessGeneratedSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Controls

open Cslib.Logic.PL
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def target : Clause Nat := [(2,true),(3,true),(5,true)]
def left : Clause Nat := [(0,true),(2,true),(4,true)]
def right : Clause Nat := [(1,true),(3,true),(4,true)]
def guard : Clause Nat := [(6,true),(7,true),(8,true)]
def relay : Clause Nat := [(5,true),(7,true),(9,true)]

def source (clash : Bool) : CNF Nat :=
  let other : List (Nat × Nat) := [(4,6),(4,7),(4,8)]
  let pairs := if clash then (0,1) :: other else other
  [target,left,right,guard] ++ pairs.map fun (p,q) => [(p,false),(q,false)]

def scope (clash : Bool) : Scope := Roots.preparedScope (WitnessSplit.prepare (source clash))
def oracle (clash : Bool) := (Semantic.prepare (scope clash)).2.1
def original (clash : Bool) : CNF Nat := (scope clash).2.zipIdx.map demand

def targetNode : Row := Latent.node (target,0)
def leftNode : Row := Latent.node (left,1)
def rightNode : Row := Latent.node (right,2)
def guardNode : Row := Latent.node (guard,3)

def remaining : Indexed := [leftNode,rightNode,guardNode]
def pending : Indexed := targetNode :: remaining
def full : Indexed := (catalog (oracle true,original true)).zipIdx
def program : CNF Nat := rules (oracle true,full)

theorem scope_rows (clash : Bool) : (scope clash).2 = [target,left,right,guard] := by
  cases clash <;> decide +kernel

private theorem original_shape (clash : Bool) : original clash = pending.map Prod.fst := by
  unfold original
  rw [scope_rows]
  rfl

private theorem index_shape (clash : Bool) : (original clash).zipIdx = pending := by
  rw [original_shape]
  rfl

private theorem active_shape :
    Latent.active (oracle true,(scope true).2.zipIdx) = pending := by decide +kernel

private theorem collision : conflict (oracle true,(1,true),(3,true)) = true := by decide +kernel

private theorem relay_shape : resolvent ((leftNode.1,rightNode.1),(1,true),(3,true)) = relay := by decide

theorem synthetic_relay : relay ∉ original true ∧ relay ∈ learn (oracle true,original true) := by
  rw [original_shape]
  refine ⟨by decide,learn_iff.mpr ?_⟩
  exact ⟨leftNode.1,by decide,rightNode.1,by decide,(1,true),by decide,(3,true),by decide,
    collision,by decide,relay_shape.symm⟩

theorem first_hop : entailsTwo (oracle true,leftNode.1,rightNode.1,relay) = true := by
  have off : BinaryClauseMinimum.Falsifiable (binary (scope true)) relay :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,compiled_zero _,by decide⟩
  apply (entailsTwo_exact (b := binary (scope true)) (compiled_binary _) _ _ _ off).mpr
  rw [← relay_shape]
  exact resolvent_exact (compiled_binary _) collision

theorem second_hop : entailsTwo (oracle true,relay,guardNode.1,targetNode.1) = true := by decide +kernel

theorem no_old_pair :
    remaining.all (fun u => remaining.all fun v => !entailsTwo (oracle true,u.1,v.1,targetNode.1)) = true := by
  decide +kernel

attribute [local irreducible] rules droppable learn catalog

private theorem originalNodesInCatalog : pending ⊆ full := by
  rw [← index_shape true]
  exact catalog_prefix (oracle true,original true)

private theorem eligible : droppable ((program,pending),targetNode) = true := by
  have hProg : program.IsHorn := rules_horn (oracle true,full)
  apply (droppable_exact (q := ((program,pending),targetNode)) hProg).mpr
  intro a good givens
  have visible : relay ∈ catalog (oracle true,original true) := by
    unfold catalog
    exact List.mem_append_right _ synthetic_relay.2
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp visible
  let mid : Row := (relay,i)
  have midFull : mid ∈ full := List.mem_zipIdx_iff_getElem?.mpr found
  have fromLeft := (demands_eval ..).mp givens leftNode (by decide)
  have fromRight := (demands_eval ..).mp givens rightNode (by decide)
  have fromGuard := (demands_eval ..).mp givens guardNode (by decide)
  have applyRule := (horn_models_iff (o := oracle true) (rows := full) a).mp good
  have midOn := applyRule leftNode (originalNodesInCatalog (by decide)) rightNode (originalNodesInCatalog (by decide)) mid midFull
    first_hop fromLeft fromRight
  exact applyRule mid midFull guardNode (originalNodesInCatalog (by decide)) targetNode (originalNodesInCatalog (by decide))
    second_hop midOn fromGuard

private theorem dropFirst : trimOne ((program,pending),targetNode) = remaining := by
  simp only [trimOne,eligible,ite_true]
  rfl

private theorem generated_shape : (Generated.prepare (scope true)).2.2 =
    (Latent.reduce (oracle true,full,pending)).map Prod.fst := by
  change ((Latent.reduce (oracle true,full,Latent.active (oracle true,(scope true).2.zipIdx))).map Prod.fst) = _
  rw [active_shape]

theorem cut_to_three : (Generated.prepare (scope true)).2.2.Sublist (remaining.map Prod.fst) := by
  have still : (trim (program,pending)).Sublist remaining := by
    unfold trim
    change (remaining.foldl (fun rs r => trimOne ((program,rs),r))
      (trimOne ((program,pending),targetNode))).Sublist remaining
    rw [dropFirst]
    exact fold_trim_sublist program remaining remaining
  rw [generated_shape]
  exact still.map Prod.fst

theorem generated_removes_target : targetNode.1 ∉ (Generated.prepare (scope true)).2.2 := by
  intro seen
  exact (by decide : targetNode.1 ∉ remaining.map Prod.fst) (cut_to_three.subset seen)

private def oldMark (i : Nat) : Bool := i != targetNode.2

private theorem old_valid : (rules (oracle true,pending)).eval oldMark = true := by
  apply (horn_models_iff (o := oracle true) (rows := pending) oldMark).mpr
  intro u hu v hv w hw edge uOn vOn
  have outside {r : Row} (hr : r ∈ pending) (on : oldMark r.2 = true) : r ∈ remaining := by
    rcases List.mem_cons.mp hr with same | tail
    · subst r
      exact ((by decide : oldMark targetNode.2 ≠ true) on).elim
    · exact tail
  rcases List.mem_cons.mp hw with head | tail
  · subst w
    have never := List.all_eq_true.mp (List.all_eq_true.mp no_old_pair u (outside hu uOn)) v (outside hv vOn)
    rw [edge] at never
    contradiction
  · exact (by decide : ∀ r ∈ remaining, oldMark r.2 = true) w tail

private theorem old_shape : (Latent.prepare (scope true)).2.2 =
    (trim (rules (oracle true,pending),pending)).map Prod.fst := by
  have originalNodes : (scope true).2.zipIdx.map Latent.node = pending := by rw [scope_rows]; rfl
  change ((Latent.reduce (oracle true,(scope true).2.zipIdx.map Latent.node,
    Latent.active (oracle true,(scope true).2.zipIdx))).map Prod.fst) = _
  rw [originalNodes,active_shape]
  rfl

theorem original_only_keeps_target : targetNode.1 ∈ (Latent.prepare (scope true)).2.2 := by
  rw [old_shape]
  by_contra absent
  let db := rules (oracle true,pending)
  have holds : (demands (trim (db,pending))).eval oldMark = true := by
    apply (demands_eval ..).mpr
    intro r hr
    have old := (trim_sublist (db,pending)).subset hr
    rcases List.mem_cons.mp old with same | rest
    · subst r
      exact (absent (List.mem_map_of_mem hr)).elim
    · exact (by decide : ∀ t ∈ remaining, oldMark t.2 = true) r rest
  have implied := (trim_exact (p := (db,pending)) (rules_horn _) old_valid).mp holds
  have on := (demands_eval ..).mp implied targetNode (List.mem_cons_self)
  exact (by decide : oldMark targetNode.2 ≠ true) on

private def separatingFlags (i : Nat) : Bool := i == 1 || i == 3 || i == 13

private theorem separation_valid : (binary (scope false)).eval separatingFlags = true := by
  decide +kernel

theorem without_collision_retains_target : targetNode.1 ∈ (Generated.prepare (scope false)).2.2 := by
  by_contra absent
  have sat : (Generated.prepare (scope false)).2.2.eval separatingFlags = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have before := (prepare_sublist (scope false)).subset hr
    change r ∈ (Semantic.required (scope false)).map demand at before
    obtain ⟨u,used,same⟩ := List.mem_map.mp before
    have raw : r ∈ original false := List.mem_map.mpr ⟨u,minimal_subset _ _ used,same⟩
    rw [original_shape] at raw
    rcases List.mem_cons.mp raw with head | rest
    · exact (absent (head ▸ hr)).elim
    · exact (by decide : ∀ d ∈ remaining.map Prod.fst, Clause.eval separatingFlags d = true) r rest
  have chosen := (prepare_eval (scope false) separation_valid).mp sat
  have originalTarget : (target,0) ∈ (scope false).2.zipIdx := by rw [scope_rows]; decide
  obtain ⟨u,hu,edge⟩ := Semantic.required_cover (scope false) (target,0) originalTarget
  have yes := (CNF.eval_eq_true_iff ..).mp chosen (demand u) (List.mem_map_of_mem hu)
  have prem : (binary (scope false) ++ [demand u]).eval separatingFlags = true := by
    rw [CNF.eval_append,separation_valid]
    simp [CNF.eval_cons,yes]
  have forced := (entails_exact (b := binary (scope false)) (compiled_binary _) (compiled_zero _)
    u (target,0)).mp edge separatingFlags prem
  exact (by decide : targetNode.1.eval separatingFlags ≠ true) forced

theorem raw_source_sat : (source true).Satisfiable :=
  ⟨fun p => p == 1 || p == 2 || p == 6,by decide +kernel⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Controls