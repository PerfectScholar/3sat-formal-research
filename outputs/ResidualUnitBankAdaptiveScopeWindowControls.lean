import ResidualUnitBankAdaptiveScopeWindowNative
import ResidualNAEClosureFixtures

/-! Distinct-scope contraction can remove a fixed core and can also leave
an irreducibly ternary relation on the visible names. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow.Controls

open Cslib.Logic.PL Cslib.Complexity
open SwitchBarrier (guards propagate_guards)
open TwoTerminal (Names localRows mem_local)
open GuardedCoreProjection (Projects)
open Barrier (build)

set_option maxHeartbeats 1500000

def naePair (u x y : Nat) : CNF Nat :=
  [[(u,true),(x,true),(y,true)],[(u,false),(x,false),(y,false)]]

def cross (o : Nat) : CNF Nat :=
  naePair o (o+1) (o+2) ++ naePair o (o+1) (o+3) ++
  naePair (o+4) (o+1) (o+2) ++ naePair (o+4) (o+1) (o+3)

theorem cross_scope_fixed : ScopeProjection.project (cross 0) = cross 0 := by decide +kernel

theorem cross_joint_contracts :
    contract (cross 0,[0]) = naePair 4 1 2 ++ naePair 4 1 3 ∧
      prepare (cross 0) = [] := by decide +kernel

def twisted : CNF Nat := naePair 0 1 2 ++
  [[(0,true),(1,false),(3,true)],[(0,false),(1,true),(3,false)]]

private def twistedPorts : ThreePortEdges.Ports := (1,2,3)

private theorem twisted_border :
    ThreePortEdges.names twistedPorts = ThreePortEdges.boundary (localRows twisted [0]) [0] := by
  decide +kernel

private theorem twisted_binary_declines : ThreePortEdges.check (localRows twisted [0]) twistedPorts = none := by
  decide +kernel

theorem twisted_ternary_summary : contract (twisted,[0]) =
    [[(1,true),(2,true),(3,false)],[(1,false),(2,false),(3,true)]] := by
  decide +kernel

theorem twisted_has_no_binary_projection :
    ¬ ∃ binary : CNF Nat, (∀ r ∈ binary,r.length ≤ 2) ∧
      ∀ a,Projects binary (ThreePortEdges.names twistedPorts) a ↔ (contract (twisted,[0])).eval a = true := by
  rintro ⟨binary,width,agree⟩
  apply ThreePortEdges.check_declines_no_binary twisted_border (by decide) twisted_binary_declines binary width
  intro a
  have localIsAll : localRows twisted [0] = twisted := by decide +kernel
  refine (agree a).trans ((contract_exact (q := (twisted,[0])) (by decide) (by decide +kernel) a).trans ?_)
  simpa only [localIsAll] using (ThreePortEdges.project_full_outside twisted_border a).symm

private theorem cross_shape : Barrier.UnitShape (build (cross 0)) :=
  Barrier.build_unit_shape (by decide +kernel)

private theorem shifted_raw : fastObstruction (build (cross 0)) = guards ++ cross 3 := by
  rw [UnitAnchor.Controls.obstruction_on_build cross_shape]
  rfl

private theorem gate_replay : (guards ++ cross 3).unitPropagate = cross 3 :=
  propagate_guards (by decide +kernel) (by decide +kernel)

private theorem old_projection : ScopeProjection.prepare (cross 3) = cross 3 := by
  have fix : ScopeProjection.project (cross 3) = cross 3 := by decide +kernel
  exact Function.iterate_fixed fix _

private theorem old_scope : SameScopeTrim.run (cross 3) = none := by decide +kernel
private theorem old_leaf : leaf (cross 3) = none := by decide +kernel
private theorem old_raw_leaf : leaf (guards ++ cross 3) = none := by decide +kernel
private theorem old_components : components 0 (cross 3) = none := by decide +kernel

private theorem leaf_empty : leaf [] = some true := by
  have hit : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  simp [leaf,narrow,hit]

theorem bank_cross_strict_extension :
    ScopeProjection.solveWithProjection 0 (build (cross 0)) = none ∧
      runWithWindows 0 (build (cross 0)) = some false := by
  have fitting := (fits_iff _).mpr cross_shape
  have sweep : PureSweep.sweep (cross 3) = cross 3 := by decide +kernel
  have notEmpty : (cross 3).isEmpty = false := rfl
  have small : NAE.SharedSelectors.widthCheck (cross 3) = true := by decide +kernel
  have normalized : prepare (cross 3) = [] := by decide +kernel
  constructor
  · simp [ScopeProjection.solveWithProjection,ScopeProjection.solveByProjection,ScopeProjection.tryProjected,
      SwitchBarrier.MixedCore.solveWithScopes,SwitchBarrier.MixedCore.solveByScope,SwitchBarrier.solveWithSweep,
      SwitchBarrier.sweepAnswer,fitting,shifted_raw,gate_replay,small,old_projection,old_scope,old_leaf,sweep,
      notEmpty,solve,whole,old_raw_leaf,old_components]
  · simp [runWithWindows,runBank,run,fitting,shifted_raw,gate_replay,small,normalized,leaf_empty]


theorem no_small_window_of_clique {f : CNF Nat} (large : 7 ≤ f.numVars)
    (coOccurs : ∀ u ∈ f.distinctVars,∀ v ∈ f.distinctVars,u ≠ v →
      ∃ r ∈ f,u ∈ r.map Prod.fst ∧ v ∈ r.map Prod.fst) : NoWindow f := by
  intro s nonempty small _ active
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ nonempty
  have activeSet : s.toFinset ⊆ f.vars.toFinset := fun v hv =>
    List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (active (List.mem_toFinset.mp hv)))
  have projection : f.vars.toFinset \ s.toFinset ⊆ (border (f,s)).toFinset := by
    intro v hv
    obtain ⟨vLive,vOff⟩ := Finset.mem_sdiff.mp hv
    have apart : v ∉ s := fun used => vOff (List.mem_toFinset.mpr used)
    obtain ⟨r,hr,uRow,vRow⟩ := coOccurs u (active hu) v
      (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp vLive)) (fun eq => apart (eq ▸ hu))
    obtain ⟨ul,uhl,eqU⟩ := List.mem_map.mp uRow
    obtain ⟨vl,hvl,eqV⟩ := List.mem_map.mp vRow
    have sliced : r ∈ localRows f s := mem_local.mpr ⟨hr,ul,uhl,eqU.symm ▸ hu⟩
    refine List.mem_toFinset.mpr (ThreePortEdges.mem_boundary.mpr ⟨?_,apart⟩)
    exact eqV ▸ CNF.mem_vars.mpr ⟨r,sliced,vl.2,hvl⟩
  have total := Finset.card_sdiff_add_card_eq_card activeSet
  have kept := (Finset.card_le_card projection).trans (List.toFinset_card_le (border (f,s)))
  have removed := (List.toFinset_card_le s).trans small
  change 7 ≤ f.vars.toFinset.card at large
  omega

theorem fano_window_fixed : NoWindow NAE.fano ∧ prepare NAE.fano = NAE.fano := by
  have no : NoWindow NAE.fano := no_small_window_of_clique (by decide +kernel) (by decide +kernel)
  have width : ∀ r ∈ NAE.fano,r.length ≤ 3 := by decide +kernel
  have fixed := (step_fixed_iff width).mpr ⟨no_window_scope_core width no,no⟩
  exact ⟨no,Function.iterate_fixed fixed _⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow.Controls
