import ResidualUnitBankAdaptiveSharedGateNative
import ResidualUnitBankAdaptiveScopeWindowControls
import ResidualProjectionWidthNeighbors

/-! A projection with a genuine four-port boundary, two distinct wide
constraints and one reusable selector. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Controls

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)

set_option maxHeartbeats 2000000

def source : CNF Nat :=
  [[(1,false),(2,false),(3,false)],[(1,false),(4,true),(5,false)],
   [(1,true),(6,true),(7,false)],[(2,true),(4,false),(6,false)],
   [(2,true),(5,true),(7,false)],[(2,false),(5,false),(7,true)],
   [(3,true),(4,false),(7,false)],[(3,false),(4,true),(7,true)],
   [(3,false),(5,false),(6,false)],[(3,true),(5,true),(6,true)]]

def selected : Names := [2,3,6]
def projected : CNF Nat := SymbolicBlock.compile (source,selected)
def shared : Pair := ((4,false),(7,false))

private theorem wide_input : ∀ r ∈ source,r.length ≤ 3 := by decide +kernel

theorem source_no_physical_window : ScopeWindow.NoWindow source :=
  ScopeWindow.Controls.no_small_window_of_clique (by decide +kernel) (by decide +kernel)

theorem selected_admits_one_gate : Packable source selected := by
  refine ⟨by decide,?_,⟨shared,?_⟩⟩
  · change ∀ r ∈ projected,r.length ≤ 4
    decide +kernel
  · change Supports projected shared
    refine ⟨by decide,by decide +kernel,?_⟩
    decide +kernel

theorem selected_has_shared_wide_rows :
    2 ≤ (wideRows projected).length ∧
      NAE.SharedSelectors.widthCheck projected = false ∧
      (∀ r ∈ pack projected 2 shared,r.length ≤ 3) := by
  have spec := selected_admits_one_gate
  have fit : Supports projected shared := by
    refine ⟨by decide,by decide +kernel,?_⟩
    decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,pack_width spec.2.1 fit⟩

private def hole (v : Nat) : Bool := v == 1 || v == 4 || v == 7
private def ports : Finset Nat := {1,4,5,7}

theorem selected_requires_width_four :
    ¬ ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 3) ∧
      ∀ a : Nat → Bool,f.eval a = true ↔ projected.eval a = true := by
  rintro ⟨f,width,same⟩
  have bad : ¬ Holds hole (encode f) := by
    intro model
    exact (by decide +kernel : projected.eval hole ≠ true)
      ((same hole).mp ((holds_encode f hole).mp model))
  have nearby : ∀ v ∈ ports,Holds (LocalWitnessRepair.overwrite hole v (!(hole v))) (encode f) := by
    intro v hv
    let update := LocalWitnessRepair.overwrite hole v (!(hole v))
    have good : projected.eval update = true := by
      simp only [ports,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel
    exact (holds_encode f update).mpr ((same update).mpr good)
  obtain ⟨row,used,big⟩ := width_of_accepting_neighbors (encode f) hole ports bad nearby
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp used).1
  have four : ports.card = 4 := by decide
  have size : r.toFinset.card ≤ 3 := (List.toFinset_card_le r).trans (width r (List.mem_toFinset.mp hr))
  omega

private theorem zero_of_no_window_small {f : CNF Nat} (cap : f.numVars ≤ 6) (no : ScopeWindow.NoWindow f) :
    f.numVars = 0 := by
  by_contra nonzero
  let s := f.distinctVars.take 3
  have length : s.length = min 3 f.numVars := by simp [s,CNF.length_distinctVars]
  have nonempty : s ≠ [] := by
    intro empty
    rw [empty] at length
    simp at length
    omega
  have contains : s ⊆ f.distinctVars := (List.take_sublist ..).subset
  have nodup : s.Nodup := (CNF.nodup_distinctVars f).sublist (List.take_sublist ..)
  have count : s.toFinset.card = s.length := List.toFinset_card_of_nodup nodup
  have subset : s.toFinset ⊆ f.vars.toFinset := fun v hv =>
    List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (contains (List.mem_toFinset.mp hv)))
  have inside : (ScopeWindow.border (f,s)).toFinset ⊆ f.vars.toFinset \ s.toFinset := by
    intro v hv
    obtain ⟨hit,off⟩ := ThreePortEdges.mem_boundary.mp (List.mem_toFinset.mp hv)
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hit
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,b,hl⟩),
      fun used => off (List.mem_toFinset.mp used)⟩
  have bdNodup : (ScopeWindow.border (f,s)).Nodup := (CNF.nodup_distinctVars _).filter _
  have size := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup bdNodup] at size
  have total := Finset.card_sdiff_add_card_eq_card subset
  change (f.vars.toFinset \ s.toFinset).card + s.toFinset.card = f.numVars at total
  have tooBig := no s nonempty (by omega) nodup contains
  omega

private theorem source_steps : step source ≠ source := by
  intro unchanged
  have no := ((step_fixed_iff wide_input).mp unchanged).2.2
  exact no selected (by decide +kernel) selected_admits_one_gate

private theorem source_rank : (prepare source).numVars ≤ 6 := by
  have named : source.numVars = 7 := by decide +kernel
  have next := step_decreases source_steps
  have len : source.distinctVars.length = 7 := (CNF.length_distinctVars _).trans named
  have order : prepare source = step^[6] (step source) := by
    unfold prepare
    rw [len]
    exact Function.iterate_succ_apply step 6 source
  have seen := (rounds_shape (step source) 6).1
  have setIncluded : (prepare source).vars.toFinset ⊆ (step source).vars.toFinset := by
    intro v hv
    have start : v ∈ (step^[6] (step source)).distinctVars := by
      rw [← order]
      exact CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (seen start))
  have less := Finset.card_le_card setIncluded
  change (prepare source).numVars ≤ (step source).numVars at less
  omega

theorem source_reduced_to_empty : prepare source = [] := by
  have no := (prepare_core wide_input).1
  have zero := zero_of_no_window_small source_rank no
  have sat : (prepare source).Satisfiable := (prepare_sat source).mpr
    ⟨fun v => v == 3 || v == 4,by decide +kernel⟩
  obtain ⟨a,model⟩ := sat
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  have used : l.1 ∈ (prepare source).vars.toFinset := List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  have positive := Finset.card_pos.mpr (show (prepare source).vars.toFinset.Nonempty from ⟨l.1,used⟩)
  change 0 < (prepare source).numVars at positive
  omega

theorem source_decided : run source = some true := by
  have normalized : source.unitPropagate = source := by decide +kernel
  have hit : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  simp [run,normalized,source_reduced_to_empty,leaf,narrow,hit]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 12000 in
theorem source_no_short_block : SymbolicBlock.NoShortBlock source :=
  (SymbolicBlock.pick_none_iff source).mp (by decide +kernel)

theorem source_strict_extension : SymbolicBlock.run source = none ∧ run source = some true := by
  have normalized : source.unitPropagate = source := by decide +kernel
  have width := (ScopeProjection.width_iff source).mpr wide_input
  have stepped : SymbolicBlock.step source = source :=
    (SymbolicBlock.step_fixed_iff wide_input).mpr ⟨source_no_physical_window,source_no_short_block⟩
  have safe : SymbolicBlock.safeStep source = source := by
    simp [SymbolicBlock.safeStep,width,stepped]
  have prepared : SymbolicBlock.prepare source = source := Function.iterate_fixed safe _
  have openLeaf : leaf source = none := by decide +kernel
  exact ⟨by simp [SymbolicBlock.run,normalized,width,prepared,openLeaf],source_decided⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Controls
