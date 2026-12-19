import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedReuseNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientFixture

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse.Controls

open Cslib.Logic.PL Cslib.Complexity
open SignedSharing (Triple)

set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

def filler : Triple := (3,4,5)
def inside : List Nat := [3,4,5]

def augment (s : State) : State := (s.1,s.2 ++ [filler])

def no : State := augment Fixture.rejected
def yes : State := augment Fixture.accepted

theorem old_misses : SignedQuotient.decide no = none ∧ SignedQuotient.decide yes = none := by decide +kernel

private theorem no_width : Width no := by change ∀ c ∈ Fixture.frame,c.length ≤ 2; decide +kernel
private theorem yes_width : Width yes := by change ∀ c ∈ Fixture.frame,c.length ≤ 2; decide +kernel

private theorem filler_removed {s : State} (available : 0 ∈ keys s)
    (clear : ∀ x ∈ s.1.vars,x ∉ inside) (closed : Ports.Closed s.2 (0,0) inside) :
    filler ∉ (RegionPeel.core 3 s).2 := by
  have complete := RegionPeel.core_clears_region (s := s) (p := (0,0))
    (RegionPeel.portPairs_exact.mpr ⟨available,available⟩) (by decide : 0 ∉ inside) (by decide : 0 ∉ inside)
    clear closed (by decide : inside.length ≤ 3) (.inl rfl)
  intro survives
  have seen : filler ∈ Ports.body (RegionPeel.core 3 s).2 inside :=
    List.mem_filter.mpr ⟨survives,by decide +kernel⟩
  rw [complete] at seen
  exact List.not_mem_nil seen

private theorem no_clear : ∀ x ∈ no.1.vars,x ∉ inside := by decide +kernel
private theorem yes_clear : ∀ x ∈ yes.1.vars,x ∉ inside := by decide +kernel

private theorem no_closed : Ports.Closed no.2 (0,0) inside := by
  unfold Ports.Closed
  decide +kernel

private theorem yes_closed : Ports.Closed yes.2 (0,0) inside := by
  unfold Ports.Closed
  decide +kernel

private theorem all_share_after {s : State} {original : Triple} (rows : s.2 = [original,filler])
    (removed : filler ∉ (RegionPeel.core 3 s).2) (same : Shares (buildPlan s) original) :
    ∀ t ∈ (RegionPeel.core 3 s).2,Shares (buildPlan s) t := by
  intro t atRow
  have old := (RegionPeel.core_rows 3 s).subset atRow
  rw [rows] at old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at old
  rcases old with rfl | rfl
  · exact same
  · exact (removed atRow).elim

attribute [local irreducible] RegionPeel.core result

private theorem result_exists {s : State} (width : Width s)
    (share : ∀ t ∈ (RegionPeel.core 3 s).2,Shares (buildPlan s) t) :
    ∃ b,result (buildPlan s) (RegionPeel.core 3 s) = some b := by
  have newWidth : Width (RegionPeel.core 3 s) := by
    unfold Width
    rw [RegionPeel.core_frame]
    exact width
  let f := contract (buildPlan s) (formula (RegionPeel.core 3 s))
  have narrow : BinaryBasis.Binary f := (contract_binary_iff newWidth _).mpr share
  have check : f.all (fun c => Decidable.decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun c h => decide_eq_true (narrow c h)
  refine ⟨TwoSAT.solve f,?_⟩
  unfold result
  change (if f.all (fun c => Decidable.decide (c.length ≤ 2)) then some (TwoSAT.solve f) else none) = _
  rw [ite_eq_left check]

private theorem no_model : ¬ Sat no := by
  rintro ⟨a,board,raw⟩
  have exactness := decide_sound
    (show Width Fixture.rejected from no_width) Fixture.opposite_decisions.1
  have impossible := exactness.mpr ⟨a,board,fun t old => raw t (List.mem_append_left _ old)⟩
  contradiction

private theorem yes_model : Sat yes := by
  let a : Nat → Bool := fun x => x == 0
  refine ⟨a,by decide +kernel,?_⟩
  change ∀ t ∈ yes.2,a t.1 = a t.2.1 ∨ a t.1 = a t.2.2
  decide +kernel

private theorem run_exists {s : State} (miss : SignedQuotient.decide s = none)
    (ready : ∃ b,result (buildPlan s) (RegionPeel.core 3 s) = some b) :
    ∃ b,run 3 s = some b := by
  obtain ⟨b,accept⟩ := ready
  have first : result (buildPlan s) s = none := by unfold result; exact miss
  exact ⟨b,by simpa [run,withPlan,first] using accept⟩

theorem opposite_after_peeling : run 3 no = some false ∧ run 3 yes = some true := by
  have hNo := filler_removed (s := no) (by decide +kernel) no_clear no_closed
  have hYes := filler_removed (s := yes) (by decide +kernel) yes_clear yes_closed
  have noShares : Shares (buildPlan no) (0,1,2) := by unfold Shares; decide +kernel
  have yesShares : Shares (buildPlan yes) (1,0,2) := by unfold Shares; decide +kernel
  obtain ⟨a,outA⟩ := run_exists old_misses.1
    (result_exists no_width (all_share_after rfl hNo noShares))
  obtain ⟨b,outB⟩ := run_exists old_misses.2
    (result_exists yes_width (all_share_after rfl hYes yesShares))
  have bTrue := (run_sound yes_width outB).mpr yes_model
  have aFalse := Bool.eq_false_iff.mpr (fun on => no_model ((run_sound no_width outA).mp on))
  exact ⟨aFalse ▸ outA,bTrue ▸ outB⟩

def contradictoryWithRow : State := ([[(4,true)],[(4,false)]],[(0,0,0)])
def contradictoryWithoutRow : State := (contradictoryWithRow.1,[])

theorem contradictory_plan_differs :
    contract (buildPlan contradictoryWithRow) (formula contradictoryWithoutRow) ≠
      reduce contradictoryWithoutRow := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse.Controls
