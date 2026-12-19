import ResidualUnitBankAdaptiveSharedGateNeutralPartRecovery

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart.Controls

open Cslib.Logic.PL Cslib.Complexity

/-! The same incidence pattern can permit both values or require one. -/
private def positiveControl : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,true)],[(0,true)]]

private def negativeControl : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(1,false)],[(0,true)]]

theorem matched_geometry : positiveControl.map (List.map Prod.fst) = negativeControl.map (List.map Prod.fst) := rfl

theorem checked_profiles :
    check (TwoTerminal.localRows positiveControl [1]) 0 1 = true ∧
    check (TwoTerminal.localRows negativeControl [1]) 0 1 = false := by decide +kernel

theorem checked_component :
    [1] ∈ qualified (positiveControl,0) ∧ [1] ∉ qualified (negativeControl,0) := by
  have live : 1 ∈ positiveControl.distinctVars := by decide +kernel
  obtain ⟨s,listed,seed⟩ := BinaryTorsoPath.Articulation.regions_cover (q := (positiveControl,0)) live (by decide)
  have names : ∀ x ∈ positiveControl.distinctVars, x = 0 ∨ x = 1 := by decide +kernel
  have known := TwoTerminal.SignedIncidence.Components.discover_mem.mp listed
  have subset : s ⊆ [1] := by
    intro x hx
    have liveX := PhaseJoin.Cofactor.Blocks.block_scope known hx
    obtain ⟨used,off⟩ := (BinaryTorsoPath.Articulation.active_iff (positiveControl,0) x).mp liveX
    exact List.mem_singleton.mpr ((names x used).resolve_left off)
  have size := (PhaseJoin.Cofactor.Blocks.block_unique known).length_le_of_subset subset
  have eq : s = [1] := by
    cases s with
    | nil => exact (List.not_mem_nil seed).elim
    | cons a tail =>
      have head := List.mem_singleton.mp (subset List.mem_cons_self)
      have rest : tail = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons,List.length_nil] at size
        omega)
      simp [head,rest]
  subst s
  refine ⟨List.mem_filter.mpr ⟨listed,?_⟩,?_⟩
  · simp [accepts,checked_profiles.1]
  · intro used
    have passed := (List.mem_filter.mp used).2
    simp [accepts,checked_profiles.2] at passed

def single : CNF Nat := [[(0,true),(1,true),(2,true)]]

private theorem single_linear : HornPair.LinearThree single := by
  refine ⟨by decide +kernel,?_⟩
  intro r hr q hq diff
  exact (diff ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm)).elim

private theorem run_small {f : CNF Nat} (contained : f.Sublist (single.relabel Tripartite.home)) :
    SharedGate.run f = some true := by
  change f.Sublist [[(0,true),(32,true),(64,true)]] at contained
  have casesF := List.sublist_singleton.mp contained
  have normalized : f.unitPropagate = f := by rcases casesF with rfl | rfl <;> decide +kernel
  have width : ∀ r ∈ f,r.length ≤ 3 := by rcases casesF with rfl | rfl <;> decide +kernel
  have small : f.numVars ≤ 3 := by rcases casesF with rfl | rfl <;> decide +kernel
  have yes : f.Satisfiable := by
    rcases casesF with rfl | rfl <;> exact ⟨fun _ => true,by decide +kernel⟩
  let g := SharedGate.prepare f
  have hasNoWindow : ScopeWindow.NoWindow g := (SharedGate.prepare_core width).1
  have visible : g.distinctVars ⊆ f.distinctVars := (SharedGate.rounds_shape f f.distinctVars.length).1
  have count := (CNF.nodup_distinctVars g).length_le_of_subset visible
  have bounded : g.distinctVars.length ≤ 3 := count.trans (by simpa only [CNF.length_distinctVars] using small)
  have noBorder : ScopeWindow.border (g,g.distinctVars) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨near,off⟩ := ThreePortEdges.mem_boundary.mp hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp near
    exact off (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,b,hl⟩))
  have emptyNames : g.distinctVars = [] := by
    by_contra nonempty
    have bound := hasNoWindow g.distinctVars nonempty bounded (CNF.nodup_distinctVars g) (fun _ h => h)
    simp [noBorder] at bound
  have empty : g = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨a,accepted⟩ := (SharedGate.prepare_sat f).mpr yes
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp accepted r hr)
    have used : l.1 ∈ g.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    simp [emptyNames] at used
  have hit : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  rw [SharedGate.run,normalized]
  change leaf g = some true
  simp [empty,leaf,narrow,hit]

theorem padded_single_decided :
    SharedGate.run (Tripartite.pad single) = none ∧ run (Tripartite.pad single) = some true := by
  have old := Tripartite.padded_leaf_declines single_linear (by decide +kernel)
  have prepared := Tripartite.normalized_pad_fixed single_linear
  have next : SharedGate.run (contract (Tripartite.pad single)) = some true :=
    run_small (f := contract (Tripartite.pad single)) (Recovery.contract_pad_sublist single)
  refine ⟨Tripartite.padded_run_declines single_linear (by decide +kernel),?_⟩
  simp only [run,prepared,fromPrepared,old,Option.orElse_none,next]

theorem padded_unsat_preserved : ¬ (contract (Tripartite.pad HornPair.exampleUnsat)).Satisfiable :=
  fun model => HornPair.example_unsat ((Tripartite.pad_sat _).mp ((contract_sat _).mp model))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart.Controls
