import ResidualColourPaletteBoundaryGateWitnessLatent

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Controls

open Cslib.Logic.PL
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 900000

def target : Clause Nat := [(2,true),(3,true),(5,true)]
def left : Clause Nat := [(0,true),(2,true),(4,true)]
def right : Clause Nat := [(1,true),(3,true),(4,true)]
def guard : Clause Nat := [(6,true),(7,true),(8,true)]
def relay : Clause Nat := [(2,true),(3,true),(4,true)]

def collisions : List (Nat × Nat) := [(2,3),(2,4),(3,4),(5,3),(5,4),(4,6),(4,7),(4,8)]

def source (clash : Bool) : CNF Nat :=
  let pairs := if clash then (0,1) :: collisions else collisions
  [target,left,right,guard,relay] ++ pairs.map fun (p,q) => [(p,false),(q,false)]

def scope (clash : Bool) : Scope := Roots.preparedScope (WitnessSplit.prepare (source clash))
def start (clash : Bool) : Prepared := Semantic.prepare (scope clash)
def targetNode : Row := node (target,0)
def leftNode : Row := node (left,1)
def rightNode : Row := node (right,2)
def guardNode : Row := node (guard,3)
def relayNode : Row := node (relay,4)

def remaining : Indexed := [leftNode,rightNode,guardNode]
def pending : Indexed := targetNode :: remaining
def full : Indexed := pending ++ [relayNode]
def oracle (clash : Bool) := (start clash).2.1
def program : CNF Nat := rules (oracle true,full)

theorem raw_scope (clash : Bool) : (scope clash).2 = [target,left,right,guard,relay] := by
  cases clash <;> decide +kernel

theorem unary : (start true).2.2 = [targetNode.1,leftNode.1,rightNode.1,guardNode.1] := by
  decide +kernel

private theorem active_shape : active (oracle true,(scope true).2.zipIdx) = pending := by decide +kernel

private theorem indexed_shape (clash : Bool) : (scope clash).2.zipIdx.map node = full := by
  rw [raw_scope]
  rfl

private theorem reindex : (start true).2.2.zipIdx = pending := by
  rw [unary]
  rfl

theorem first_hop : entailsTwo (oracle true,leftNode.1,rightNode.1,relayNode.1) = true := by
  decide +kernel

theorem second_hop : entailsTwo (oracle true,relayNode.1,guardNode.1,targetNode.1) = true := by
  decide +kernel

theorem no_old_pair :
    remaining.all (fun u => remaining.all fun v => !entailsTwo (oracle true,u.1,v.1,targetNode.1)) = true := by
  decide +kernel

attribute [local irreducible] rules droppable

private theorem hornApply {db : CNF Nat} {a : Nat → Bool} {u v w : Nat}
    (allowed : db.eval a = true) (edge : implication (u,v,w) ∈ db)
    (left : a u = true) (right : a v = true) : a w = true := by
  have h := (CNF.eval_eq_true_iff ..).mp allowed _ edge
  simpa [implication,Clause.eval_cons,Literal.eval,left,right] using h

private theorem eligible : droppable ((program,pending),targetNode) = true := by
  have horn : program.IsHorn := rules_horn (oracle true,full)
  apply (droppable_exact (q := ((program,pending),targetNode)) horn).mpr
  intro a good givens
  have hop₁ := rule_mem (p := (oracle true,full))
    (u := leftNode) (v := rightNode) (w := relayNode) (by decide) (by decide) (by decide) first_hop
  have hop₂ := rule_mem (p := (oracle true,full))
    (u := relayNode) (v := guardNode) (w := targetNode) (by decide) (by decide) (by decide) second_hop
  have l := (demands_eval ..).mp givens leftNode (by decide)
  have r := (demands_eval ..).mp givens rightNode (by decide)
  have g := (demands_eval ..).mp givens guardNode (by decide)
  exact hornApply good hop₂ (hornApply good hop₁ l r) g

private theorem dropFirst : trimOne ((program,pending),targetNode) = remaining := by
  simp only [trimOne,eligible,ite_true]
  rfl

private theorem prepared_shape : (Latent.prepare (scope true)).2.2 =
    (reduce (oracle true,full,pending)).map Prod.fst := by
  change ((reduce (oracle true,(scope true).2.zipIdx.map node,
    active (oracle true,(scope true).2.zipIdx))).map Prod.fst) = _
  rw [indexed_shape,active_shape]

theorem cut_to_three : (Latent.prepare (scope true)).2.2.Sublist (remaining.map Prod.fst) := by
  have still : (trim (program,pending)).Sublist remaining := by
    unfold trim
    change (remaining.foldl (fun rs r => trimOne ((program,rs),r))
      (trimOne ((program,pending),targetNode))).Sublist remaining
    rw [dropFirst]
    exact fold_trim_sublist program remaining remaining
  rw [prepared_shape]
  exact still.map Prod.fst

theorem with_relay_removes_target : targetNode.1 ∉ (Latent.prepare (scope true)).2.2 := by
  intro seen
  exact (by decide : targetNode.1 ∉ remaining.map Prod.fst) (cut_to_three.subset seen)

private def oldMark (i : Nat) : Bool := i != targetNode.2

private theorem old_valid : (rules (oracle true,pending)).eval oldMark = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  unfold rules at hd
  obtain ⟨w,hw,fromTarget⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,hu,fromSource⟩ := List.mem_flatMap.mp fromTarget
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp fromSource
  obtain ⟨oldU,originU,rfl⟩ := List.mem_map.mp hu
  obtain ⟨oldV,originV,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases List.mem_cons.mp hw with head | tail
  · subst w
    rcases List.mem_cons.mp originU with first | fromU
    · subst oldU
      exact ⟨(targetNode.2,false),List.mem_cons_self,by simp [oldMark]⟩
    rcases List.mem_cons.mp originV with first | fromV
    · subst oldV
      exact ⟨(targetNode.2,false),by simp [implication],by simp [oldMark]⟩
    have impossible := List.all_eq_true.mp (List.all_eq_true.mp no_old_pair oldU fromU) oldV fromV
    have hit : entailsTwo (oracle true,oldU.1,oldV.1,targetNode.1) = true := (List.mem_filter.mp hv).2
    rw [hit] at impossible
    contradiction
  · have on := (by decide : ∀ r ∈ remaining, oldMark r.2 = true) w tail
    exact ⟨(w.2,true),by simp [implication],on⟩

theorem old_keeps_target : targetNode.1 ∈ (PairDemands.prepare (scope true)).2.2 := by
  change targetNode.1 ∈ ((trim (rules (oracle true,(start true).2.2.zipIdx),
    (start true).2.2.zipIdx)).map Prod.fst)
  rw [reindex]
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

theorem without_collision_breaks_first_hop :
    entailsTwo (oracle false,leftNode.1,rightNode.1,relayNode.1) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have falsifiable : BinaryClauseMinimum.Falsifiable (binary (scope false)) relayNode.1 :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,compiled_zero _,demand_zero (relay,4)⟩
  have prem : (binary (scope false) ++ [leftNode.1,rightNode.1]).eval separatingFlags = true := by
    rw [CNF.eval_append,separation_valid]
    decide
  have forced := (entailsTwo_exact (compiled_binary _) _ _ _ falsifiable).mp hit separatingFlags prem
  exact (by decide : relayNode.1.eval separatingFlags ≠ true) forced

private theorem target_in_raw : (target,0) ∈ (scope false).2.zipIdx := by
  rw [raw_scope]
  decide

private theorem relay_not_required : (relay,4) ∉ Semantic.required (scope false) := by
  intro kept
  have relay_in : (relay,4) ∈ (scope false).2.zipIdx := by rw [raw_scope]; decide
  have arrow := Semantic.topology_implies target_in_raw relay_in
    (show reaches (reachTable (scope false)) (target,0) (relay,4) = true by decide +kernel)
  have prior : strict (entails (oracle false)) (target,0) (relay,4) = true :=
    strict_exact.mpr ⟨arrow,.inr (by decide)⟩
  exact (minimal_exact.mp kept).2 _ target_in_raw prior

theorem without_collision_keeps_target : targetNode.1 ∈ (Latent.prepare (scope false)).2.2 := by
  by_contra absent
  have sat : (Latent.prepare (scope false)).2.2.eval separatingFlags = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have before := (prepare_sublist (scope false)).subset hr
    change r ∈ (Semantic.required (scope false)).map demand at before
    obtain ⟨u,used,rfl⟩ := List.mem_map.mp before
    have member := minimal_subset _ _ used
    rw [raw_scope] at member
    change u ∈ [(target,0),(left,1),(right,2),(guard,3)] ++ [(relay,4)] at member
    rcases List.mem_append.mp member with first | last
    · have raw : demand u ∈ targetNode.1 :: remaining.map Prod.fst :=
        List.mem_map_of_mem (f := demand) first
      rcases List.mem_cons.mp raw with same | rest
      · exact (absent (same ▸ hr)).elim
      · exact (by decide : ∀ d ∈ remaining.map Prod.fst, Clause.eval separatingFlags d = true)
          (demand u) rest
    · exact (relay_not_required ((List.mem_singleton.mp last) ▸ used)).elim
  have chosen := (prepare_eval (scope false) separation_valid).mp sat
  obtain ⟨u,hu,edge⟩ := Semantic.required_cover (scope false) (target,0) target_in_raw
  have yes := (CNF.eval_eq_true_iff ..).mp chosen (demand u) (List.mem_map_of_mem hu)
  have premises : (binary (scope false) ++ [demand u]).eval separatingFlags = true := by
    rw [CNF.eval_append,separation_valid]
    simp [CNF.eval_cons,yes]
  have forced := (entails_exact (b := binary (scope false)) (compiled_binary _) (compiled_zero _)
    u (target,0)).mp edge separatingFlags premises
  exact (by decide : targetNode.1.eval separatingFlags ≠ true) forced

theorem raw_source_sat : (source true).Satisfiable :=
  ⟨fun p => p == 1 || p == 2 || p == 6,by decide +kernel⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Controls