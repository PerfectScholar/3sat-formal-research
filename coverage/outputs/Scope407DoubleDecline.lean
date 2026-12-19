import ResidualScopeAffineSamplesNative
import DirectRecognitionNative

/-! A two-row escape from the frozen #407 plus direct #374 cap-zero portfolio. -/
namespace CanonicalResidual.Coverage.Scope407DoubleDecline

open Cslib.Logic.PL ProjectionWidth SemanticSupport
open ConflictTransversal ConflictTransversal.ClassRelaxation
open PhaseJoin.Cofactor.HornBlock ProjectionWidth.ChoiceBipartite.SideProjection

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def negative (u v : Nat) : Clause Nat := [(u,false),(v,false)]
def base : CNF Nat := [(0,3),(0,4),(1,3),(1,4),(2,5)].map (fun (u,v) => negative u v)
def rows : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]
def witness : CNF Nat := base ++ rows

/-- Same raw CNF on both routes, with no intervening rewrite. -/
def portfolio (f : CNF Nat) : Option Bool :=
  (ScopeAffineSamples.run f).orElse (fun _ => DirectRecognition.solve 0 f)

private def model (v : Nat) : Bool := v == 0 || v == 5
private theorem model_valid : witness.eval model = true := by decide +kernel
theorem satisfiable : witness.Satisfiable := ⟨model,model_valid⟩

private theorem width : ∀ r ∈ witness, r.length ≤ 3 := by
  have audit : witness.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp audit r used)

private theorem width_gate : NAE.SharedSelectors.widthCheck witness = true := by decide +kernel

def scopes : List (List Nat) := (ScopeConsistency.tables witness).map Prod.fst

/-- The endpoints of the first edge both survive, but no later
scope can be its common parent. This certifies the actual order obstruction. -/
theorem first_scope_obstruction :
    scopes.head? = some [0,3] ∧
    ScopeConsistency.border [0,3] scopes.tail = [0,3] ∧
    ScopeConsistency.fits [0,3] scopes.tail = false := by decide +kernel

theorem no_scope_order : ScopeConsistency.checkOrder scopes = false := by decide +kernel

/-- Even choosing another first scope does not help at the first elimination step. -/
theorem every_first_scope_blocked :
    ∀ ns ∈ scopes, ScopeConsistency.fits ns (scopes.erase ns) = false := by
  have h : scopes.all (fun ns => !ScopeConsistency.fits ns (scopes.erase ns)) = true :=
    by decide +kernel
  intro ns used
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h ns used

private theorem tables_model : ScopeConsistency.Models (ScopeConsistency.tables witness) model :=
  (ScopeConsistency.tables_exact width model).mpr model_valid

private theorem close_live :
    ScopeConsistency.emptyTable (ScopeConsistency.close (ScopeConsistency.tables witness)) = false :=
  Bool.eq_false_iff.mpr (fun h =>
    ScopeConsistency.empty_rejects h model ((ScopeConsistency.models_close _ model).mpr tables_model))

private theorem consistency_attempt_none : ScopeConsistency.attempt witness = none := by
  have order : ScopeConsistency.checkOrder ((ScopeConsistency.tables witness).map Prod.fst) = false :=
    no_scope_order
  simp only [ScopeConsistency.attempt, width_gate, ite_true, ScopeConsistency.test,
    close_live, order, Bool.false_eq_true, ite_false]

private theorem edges_empty : ScopeInterface.edges witness = [] := by decide +kernel
private theorem lowered_same : SameScopeTrim.cachedLowered witness = witness := by decide +kernel
private theorem pair_readback_none : PairReadback.terminal witness = none := by decide +native
private theorem horn_none : Orientation.decideHorn witness = none := by decide +native

private theorem interface_none : ScopeInterface.solve witness = none := by
  have old : SameScopeTrim.run witness = none := by
    simp only [SameScopeTrim.run, width_gate, ite_true, lowered_same, SameScopeTrim.endStage,
      pair_readback_none, Option.orElse_none, horn_none]
  have pass (n : Nat) (done : Bool) :
      ((HornPair.nextWith ScopeInterface.edges)^[n] (witness,done)).1 = witness := by
    induction n generalizing done with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, HornPair.nextWith_of_empty edges_empty done]
      exact ih true
  have unchanged : ScopeInterface.saturate witness = witness := pass witness.numVars false
  simp only [ScopeInterface.solve, ScopeInterface.run, ScopeInterface.merged, old, edges_empty,
    List.isEmpty_nil, ite_true, Option.orElse_none, unchanged]

private theorem pair_lift_does_not_reject :
    ScopePairLift.reject (ScopeConsistency.tables witness) = false :=
  Bool.eq_false_iff.mpr (fun h => ScopePairLift.reject_sound h model tables_model)

private theorem affine_does_not_reject :
    ScopeAffineSamples.refutes (ScopeConsistency.tables witness) = false :=
  Bool.eq_false_iff.mpr (fun h => ScopeAffineSamples.refutes_sound h model tables_model)

theorem core_none : ScopeAffineSamples.run witness = none := by
  have pair : ScopePairLift.attempt witness = none := by
    simp only [ScopePairLift.attempt, width_gate, Bool.true_and, pair_lift_does_not_reject,
      Bool.false_eq_true, ite_false]
  have affine : ScopeAffineSamples.attempt witness = none := by
    simp only [ScopeAffineSamples.attempt, width_gate, Bool.true_and, affine_does_not_reject,
      Bool.false_eq_true, ite_false]
  simp only [ScopeAffineSamples.run, affine, Option.orElse_none, ScopePairLift.run, pair,
    ScopeConsistency.run, consistency_attempt_none, interface_none]

section
open BinaryAffine (Lit binaryCore boundary summary blocked)

private theorem core_eq : binaryCore witness = base := by decide +kernel
private theorem remaining_eq : ChoicePath.remaining witness = rows := by decide +kernel
private def palette : List Lit := (List.range 6).map (fun v => (v,true))
private abbrev table := summary (binaryCore witness) (boundary witness)

attribute [local irreducible] BinaryAffine.summary

private theorem blocked_exact {pins : List Lit} (inScope : pins ⊆ palette) :
    blocked table pins = true ↔
      ¬ ∃ a : Nat → Bool, (binaryCore witness).eval a = true ∧ BoundaryStates.Fits a pins := by
  have ok : palette.all (fun l => (boundary witness).contains (Unate.flip l)) = true := by decide +kernel
  exact BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width witness) (fun l h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp ok l (inScope h)))

private theorem option_live {l : Lit} (inScope : l ∈ palette) :
    ChoicePath.live (table, []) l = true := by
  have all : palette.all (fun p => (binaryCore witness).eval (fun v => v == p.1) && p.2) = true :=
    by decide +kernel
  have ⟨binary,pol⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l inScope)
  have fit : BoundaryStates.Fits (fun v => v == l.1) [l] := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    simpa only [beq_self_eq_true] using pol.symm
  have single_in_scope : [l] ⊆ palette := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact inScope
  have ok : blocked table [l] = false := Bool.eq_false_iff.mpr (fun h =>
    (blocked_exact single_in_scope).mp h ⟨_,binary,fit⟩)
  simp only [ChoicePath.live, ok, Bool.not_false]

private theorem actual_graph : directGraph witness = graphWith table rows := by
  have inScope : rows.all (fun r => r.all palette.contains) = true := by decide +kernel
  have trim : PinnedChoices.trim table [] rows = rows := by
    unfold PinnedChoices.trim
    calc
      _ = rows.map id := by
        apply List.map_congr_left
        intro r hr
        apply List.filter_eq_self.mpr
        intro l hl
        exact option_live (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp inScope r hr) l hl))
      _ = rows := by simp
  change graphWith table (PinnedChoices.trim table [] (ChoicePath.remaining witness)) = _
  rw [remaining_eq, trim]

private theorem option_edge {a b : Vertex} {u v : Nat}
    (aSlot : actual rows a = some (u,true)) (bSlot : actual rows b = some (v,true))
    (asc : a.1 < b.1) (pn : [(u,true),(v,true)] ⊆ palette) (nc : negative u v ∈ base) :
    Adjacent (directGraph witness).2 a b := by
  have present : negative u v ∈ binaryCore witness := by rw [core_eq]; exact nc
  have bad : blocked table [(u,true),(v,true)] = true := (blocked_exact pn).mpr (by
    rintro ⟨m, live, fits⟩
    have hit := (CNF.eval_eq_true_iff ..).mp live (negative u v) present
    have hu := fits (u,true) (by simp)
    have hv := fits (v,true) (by simp)
    simp [negative,Clause.eval_cons,Literal.eval,hu,hv] at hit)
  have no : ChoicePath.compatible table (u,true) (v,true) = false := by
    simp only [ChoicePath.compatible, bad, Bool.not_true]
  rw [actual_graph]
  exact Or.inl (graph_edge_iff.mpr ⟨_,_,aSlot,bSlot,asc,no⟩)

theorem square_edges :
    Adjacent (directGraph witness).2 (0,0) (1,0) ∧
    Adjacent (directGraph witness).2 (0,0) (1,1) ∧
    Adjacent (directGraph witness).2 (0,1) (1,0) ∧
    Adjacent (directGraph witness).2 (0,1) (1,1) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine option_edge (u := 0) (v := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 0) (v := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 1) (v := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 1) (v := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel

private def path : Fin 4 → Vertex := ![(0,0),(1,0),(0,1),(1,1)]

private theorem path_injective : Function.Injective path := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The square contains a four-vertex path, so no labeling of this exact
direct graph is a Shape, independently of the deficit cap. -/
theorem no_direct_shape :
    ¬ ∃ ls : Labels, Shape (directGraph witness,ls) := by
  rintro ⟨ls,h⟩
  obtain ⟨ab,_,cb,cd⟩ := square_edges
  exact DirectShape.no_four_vertex_path h path path_injective ab
    (cb.elim Or.inr Or.inl) cd

private theorem binary_live : DirectRecognition.blockedBase witness = false :=
  Bool.eq_false_iff.mpr (fun h => ((DirectRecognition.base_blocked_iff witness).mp h)
    ⟨fun _ => false, by decide +kernel⟩)

theorem direct_none (cap : Nat) : DirectRecognition.solve cap witness = none := by
  have no := (DirectRecognition.none_iff _).mpr no_direct_shape
  simp only [DirectRecognition.solve, binary_live, Bool.false_eq_true, ite_false, no, Option.bind_none]

end

theorem double_decline :
    ScopeAffineSamples.run witness = none ∧ DirectRecognition.solve 0 witness = none ∧
    portfolio witness = none ∧ witness.Satisfiable := by
  exact ⟨core_none,direct_none 0,by simp only [portfolio, core_none, Option.orElse_none, direct_none],satisfiable⟩

end CanonicalResidual.Coverage.Scope407DoubleDecline

#print axioms CanonicalResidual.Coverage.Scope407DoubleDecline.double_decline

