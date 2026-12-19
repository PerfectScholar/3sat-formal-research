import ResidualColourPaletteBoundaryGateWitnessSaturationSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.Controls

open Cslib.Logic.PL
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

def target : Clause Nat := [(2,true),(3,true),(5,true)]
def left : Clause Nat := [(0,true),(2,true),(4,true)]
def right : Clause Nat := [(1,true),(3,true),(4,true)]
def bridge : Clause Nat := [(6,true),(7,true),(3,true)]
def guard : Clause Nat := [(8,true),(9,true),(10,true)]
def relay : Clause Nat := [(5,true),(7,true),(9,true)]
def joiner : Clause Nat := [(5,true),(15,true),(7,true)]

def source : CNF Nat :=
  let collisions : List (Nat × Nat) := [(0,1),(4,6),(7,8),(7,9),(7,10)]
  [target,left,right,bridge,guard] ++ collisions.map fun (p,q) => [(p,false),(q,false)]

def scope : Scope := Roots.preparedScope (WitnessSplit.prepare source)
def original : CNF Nat := scope.2.zipIdx.map demand
def oracle := (Semantic.prepare scope).2.1
def query : Query := (oracle,original)

def targetNode : Row := Latent.node (target,0)
def leftNode : Row := Latent.node (left,1)
def rightNode : Row := Latent.node (right,2)
def bridgeNode : Row := Latent.node (bridge,3)
def guardNode : Row := Latent.node (guard,4)

def remaining : Indexed := [leftNode,rightNode,bridgeNode,guardNode]
def pending : Indexed := targetNode :: remaining
def learnedOnce : CNF Nat :=
  [relay,[(7,true),(5,true),(9,true)],[(3,true),(15,true),(7,true)],[(15,true),(3,true),(7,true)]]
def oldOther : Indexed := (remaining.map Prod.fst ++ learnedOnce).zipIdx 1
def oldRows : Indexed := targetNode :: oldOther
def full : Indexed := (closedCatalog query).zipIdx
def program : CNF Nat := rules (oracle,full)

theorem scope_rows : scope.2 = [target,left,right,bridge,guard] := by decide +kernel

private theorem original_shape : original = pending.map Prod.fst := by
  unfold original
  rw [scope_rows]
  rfl

private theorem index_shape : original.zipIdx = pending := by
  rw [original_shape]
  rfl

private theorem active_shape : Latent.active (oracle,scope.2.zipIdx) = pending := by decide +kernel

theorem once_shape : learn query = learnedOnce := by decide +kernel

private theorem old_rows_shape : (catalog query).zipIdx = oldRows := by
  change (original ++ learn query).zipIdx = oldRows
  rw [original_shape,once_shape]
  rfl

private theorem joiner_early_absent : joiner ∉ catalog query := by
  change joiner ∉ original ++ learn query
  rw [original_shape,once_shape]
  decide

private theorem first_collision : conflict (oracle,(1,true),(3,true)) = true := by decide +kernel
private theorem next_collision : conflict (oracle,(9,true),(13,true)) = true := by decide +kernel
private theorem relay_shape : resolvent ((leftNode.1,rightNode.1),(1,true),(3,true)) = relay := by decide
private theorem joiner_shape : resolvent ((relay,bridgeNode.1),(9,true),(13,true)) = joiner := by decide

theorem joiner_after_two : joiner ∈ original ++ (step query)^[2] [] := by
  have relayLearned : relay ∈ learn (oracle,original ++ ([] : CNF Nat)) := by
    rw [List.append_nil]
    change relay ∈ learn query
    rw [once_shape]
    exact List.mem_cons_self
  have inRound := learn_next query [] relayLearned
  have bridgeOrig : bridgeNode.1 ∈ original := by rw [original_shape]; decide
  have next : joiner ∈ learn (oracle,original ++ step query []) := learn_iff.mpr
    ⟨relay,inRound,bridgeNode.1,List.mem_append_left _ bridgeOrig,(9,true),by decide,(13,true),by decide,
      next_collision,by decide,joiner_shape.symm⟩
  exact learn_next query (step query []) next

theorem joiner_needs_second_round :
    joiner ∉ catalog query ∧ joiner ∈ original ++ (step query)^[2] [] :=
  ⟨joiner_early_absent,joiner_after_two⟩

private theorem first_hop : entailsTwo (oracle,leftNode.1,rightNode.1,relay) = true := by
  have off : BinaryClauseMinimum.Falsifiable (binary scope) relay :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,compiled_zero _,by decide⟩
  apply (entailsTwo_exact (b := binary scope) (compiled_binary _) _ _ _ off).mpr
  rw [← relay_shape]
  exact resolvent_exact (compiled_binary _) first_collision

private theorem second_hop : entailsTwo (oracle,relay,bridgeNode.1,joiner) = true := by
  have off : BinaryClauseMinimum.Falsifiable (binary scope) joiner :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,compiled_zero _,by decide⟩
  apply (entailsTwo_exact (b := binary scope) (compiled_binary _) _ _ _ off).mpr
  rw [← joiner_shape]
  exact resolvent_exact (compiled_binary _) next_collision

private theorem third_hop : entailsTwo (oracle,joiner,guardNode.1,targetNode.1) = true := by decide +kernel

private theorem relay_full : relay ∈ closedCatalog query := by
  have learned : relay ∈ learn query := by rw [once_shape]; exact List.mem_cons_self
  have sub : original ⊆ (closedCatalog query) := List.subset_append_left _ _
  exact close_fixed query (learn_mono oracle sub learned)

private theorem joiner_full : joiner ∈ closedCatalog query := by
  have enough : 2 ≤ fuel query.2 := by
    change 2 ≤ fuel original
    rw [original_shape]
    decide
  have roundPrefix := rounds_sublist query _ _ enough
  have tail : ((step query)^[2] []).Sublist (close query) := by
    simpa only [close,(tick_rounds query _).1] using roundPrefix
  exact (List.Sublist.append (List.Sublist.refl _) tail).subset joiner_after_two

private def m₀ (i : Nat) : Bool := i == 9 || i == 3 || i == 17
private def m₁ (i : Nat) : Bool := i == 9 || i == 15
private def m₂ (i : Nat) : Bool := i == 13 || i == 3 || i == 17

private theorem valid₀ : (binary scope).eval m₀ = true := by decide +kernel
private theorem valid₁ : (binary scope).eval m₁ = true := by decide +kernel
private theorem valid₂ : (binary scope).eval m₂ = true := by decide +kernel

private theorem pair_exceptions : ∀ u ∈ oldOther, ∀ v ∈ oldOther,
    (u.1.eval m₀ = true ∧ v.1.eval m₀ = true) ∨
    (u.1.eval m₁ = true ∧ v.1.eval m₁ = true) ∨
    (u.1.eval m₂ = true ∧ v.1.eval m₂ = true) := by decide

theorem once_no_pair {u v : Row} (hu : u ∈ oldOther) (hv : v ∈ oldOther) :
    entailsTwo (oracle,u.1,v.1,targetNode.1) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have off : BinaryClauseMinimum.Falsifiable (binary scope) targetNode.1 :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,compiled_zero _,demand_zero (target,0)⟩
  have forces := (entailsTwo_exact (b := binary scope) (compiled_binary _) _ _ _ off).mp yes
  have counter (a : Nat → Bool) (base : (binary scope).eval a = true) (none : targetNode.1.eval a = false)
      (source : u.1.eval a = true ∧ v.1.eval a = true) : False := by
    have prem : (binary scope ++ [u.1,v.1]).eval a = true := by
      rw [CNF.eval_append,base]
      simp [CNF.eval_cons,source.1,source.2]
    exact Bool.false_ne_true (none.symm.trans (forces a prem))
  rcases pair_exceptions u hu v hv with h | h | h
  · exact counter m₀ valid₀ (by decide) h
  · exact counter m₁ valid₁ (by decide) h
  · exact counter m₂ valid₂ (by decide) h

attribute [local irreducible] close closedCatalog catalog rules droppable

private theorem prepared_shape : (Saturation.prepare scope).2.2 =
    (Latent.reduce (oracle,full,pending)).map Prod.fst := by
  change ((Latent.reduce (oracle,full,Latent.active (oracle,scope.2.zipIdx))).map Prod.fst) = _
  rw [active_shape]

private theorem original_visible : pending ⊆ full := by
  rw [← index_shape]
  exact closedCatalog_prefix query

private theorem eligible : droppable ((program,pending),targetNode) = true := by
  have horn : program.IsHorn := rules_horn (oracle,full)
  apply (droppable_exact (q := ((program,pending),targetNode)) horn).mpr
  intro a allowed rest
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp relay_full
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp joiner_full
  let middle : Row := (relay,i)
  let last : Row := (joiner,j)
  have middleIn : middle ∈ full := List.mem_zipIdx_iff_getElem?.mpr atI
  have lastIn : last ∈ full := List.mem_zipIdx_iff_getElem?.mpr atJ
  have incl := (horn_models_iff (o := oracle) (rows := full) a).mp allowed
  have fromLeft := (demands_eval ..).mp rest leftNode (by decide)
  have fromRight := (demands_eval ..).mp rest rightNode (by decide)
  have fromBridge := (demands_eval ..).mp rest bridgeNode (by decide)
  have fromGuard := (demands_eval ..).mp rest guardNode (by decide)
  have onMiddle := incl leftNode (original_visible (by decide)) rightNode (original_visible (by decide))
    middle middleIn first_hop fromLeft fromRight
  have onLast := incl middle middleIn bridgeNode (original_visible (by decide))
    last lastIn second_hop onMiddle fromBridge
  exact incl last lastIn guardNode (original_visible (by decide)) targetNode (original_visible (by decide))
    third_hop onLast fromGuard

private theorem dropFirst : trimOne ((program,pending),targetNode) = remaining := by
  simp only [trimOne,eligible,ite_true]
  rfl

theorem cut_to_four : (Saturation.prepare scope).2.2.Sublist (remaining.map Prod.fst) := by
  have still : (trim (program,pending)).Sublist remaining := by
    unfold trim
    change (remaining.foldl (fun rs r => trimOne ((program,rs),r))
      (trimOne ((program,pending),targetNode))).Sublist remaining
    rw [dropFirst]
    exact fold_trim_sublist program remaining remaining
  rw [prepared_shape]
  exact still.map Prod.fst

theorem saturation_removes_target : targetNode.1 ∉ (Saturation.prepare scope).2.2 := by
  intro seen
  exact (by decide : targetNode.1 ∉ remaining.map Prod.fst) (cut_to_four.subset seen)

private def oldMark (i : Nat) : Bool := i != targetNode.2

private theorem old_valid : (rules (oracle,oldRows)).eval oldMark = true := by
  apply (horn_models_iff (o := oracle) (rows := oldRows) oldMark).mpr
  intro u hu v hv w hw edge uOn vOn
  have outside {r : Row} (hr : r ∈ oldRows) (on : oldMark r.2 = true) : r ∈ oldOther := by
    rcases List.mem_cons.mp hr with same | tail
    · subst r
      exact ((by decide : oldMark targetNode.2 ≠ true) on).elim
    · exact tail
  rcases List.mem_cons.mp hw with head | tail
  · subst w
    exact (Bool.false_ne_true ((once_no_pair (outside hu uOn) (outside hv vOn)).symm.trans edge)).elim
  · exact (by decide : ∀ r ∈ oldOther, oldMark r.2 = true) w tail

private theorem old_shape : (Generated.prepare scope).2.2 =
    (trim (rules (oracle,oldRows),pending)).map Prod.fst := by
  change ((Latent.reduce (oracle,(catalog query).zipIdx,Latent.active (oracle,scope.2.zipIdx))).map Prod.fst) = _
  rw [old_rows_shape,active_shape]
  rfl

theorem one_pass_keeps_target : targetNode.1 ∈ (Generated.prepare scope).2.2 := by
  rw [old_shape]
  by_contra absent
  let db := rules (oracle,oldRows)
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

theorem raw_source_sat : source.Satisfiable :=
  ⟨fun p => p == 2 || p == 3 || p == 8,by decide +kernel⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.Controls