import ResidualPrivateLinkCoreRepair
import ResidualWitnessPreferenceObstruction

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Repair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.SharedBinaryProbeClosure
open PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair
  (plan names initial rounds covered repaired revise rounds_solved_stays old_run_declines)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

theorem chain_changes :
    (List.range 4).filter (revise (GuardImplicationTable.build
      ([[(0,false),(1,true)],[(1,false),(2,true)]] : CNF Nat)) (0,true) (fun _ => false)) = [0,1,2] := by
  decide +kernel

private def missed (i : Nat) : Clause Nat := [(10*i,false),(10*i+1,false),(10*i+2,false)]

private def arm (i : Nat) : CNF Nat :=
  let v := 10*i
  [missed i,[(v,true),(v+3,true),(v+4,true)],[(v+1,true),(v+5,true),(v+6,true)],
    [(v+2,true),(v+7,true),(v+8,true)],[(v+3,true),(30,true),(v+9,true)]]

def fixture : CNF Nat := (List.range 3).flatMap arm

private theorem linear : HornPair.LinearThree fixture := by unfold HornPair.LinearThree; decide +kernel

private theorem avoid_group {c : Clause Nat} (few : c.length ≤ 2) : ∃ i : Fin 3, ∀ l ∈ c,l.1/10 ≠ i.val := by
  by_contra! all
  let groups := (c.map (fun l => l.1 / 10)).toFinset
  have covers : Finset.univ.image (Fin.val : Fin 3 → Nat) ⊆ groups := by
    intro v used
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨l,hl,whereAt⟩ := all i
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,whereAt⟩)
  have lower := Finset.card_le_card covers
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_univ,Fintype.card_fin] at lower
  have upper := List.toFinset_card_le (c.map (fun l => l.1 / 10))
  rw [List.length_map] at upper
  change groups.card ≤ c.length at upper
  omega

private def touches (i : Fin 3) (s : Clause Nat) : Bool :=
  s.any (fun l => decide (l.1 ∈ support (missed i.val)))

private theorem untouched_scope (i : Fin 3) :
    fixture.all (fun s => !touches i s || s.all (fun l => l.1 / 10 == i.val)) = true := by
  fin_cases i <;> decide +kernel

theorem prior_core_none : SharedBinaryProbeClosure.Witness.run fixture = none := by
  apply old_run_declines linear
  intro c hc
  obtain ⟨i,away⟩ := avoid_group ((BinaryCoreSummary.catalog_spec _ _).mp hc).1
  refine ⟨missed i.val,?_,?_,?_⟩
  · fin_cases i <;> decide +kernel
  · intro s hs l hl hMiss
    have seen : touches i s = true := List.any_eq_true.mpr ⟨l,hl,decide_eq_true hMiss⟩
    have scope := List.all_eq_true.mp (untouched_scope i) s hs
    have all : s.all (fun l => l.1 / 10 == i.val) = true := by simpa [seen] using scope
    apply Finset.disjoint_left.mpr
    intro v fromS fromC
    obtain ⟨k,hk,rfl⟩ := support_mem.mp fromC
    obtain ⟨x,hx,name⟩ := support_mem.mp fromS
    exact away k hk (name ▸ beq_iff_eq.mp (List.all_eq_true.mp all x hx))
  · fin_cases i <;> decide +kernel

private abbrev q := plan fixture []
private abbrev repairStep := SharedBinaryProbeClosure.Witness.Repair.step
private abbrev a₀ := initial fixture []
private def a₁ := a₀.filter (· != 0)
private def a₂ := a₁.filter (· != 10)
private def a₃ := a₂.filter (· != 20)

theorem three_repairs :
    repairStep q a₀ = a₁ ∧ repairStep q a₁ = a₂ ∧ repairStep q a₂ = a₃ ∧ fixture.eval a₃.contains = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem repaired_core_sat : SharedBinaryProbeClosure.Witness.Repair.probe fixture [] [] = true := by
  obtain ⟨move₀,move₁,move₂,done⟩ := three_repairs
  have exact₃ : rounds fixture [] 3 = a₃ := by
    change repairStep q (repairStep q (repairStep q a₀)) = a₃
    rw [move₀,move₁,move₂]
  have model₃ : fixture.eval (rounds fixture [] 3).contains = true := exact₃.symm ▸ done
  have final : fixture.eval (repaired fixture []).contains = true := by
    change fixture.eval (rounds fixture [] (3+12)).contains = true
    rw [rounds_solved_stays model₃ 12]
    exact model₃
  have live : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  rw [SharedBinaryProbeClosure.Witness.Repair.probe,
    SharedBinaryProbeClosure.Witness.prepared_empty_of_linear linear]
  change (TwoSAT.solve ([] : CNF Nat) && fixture.eval (repaired fixture []).contains) = true
  exact Bool.and_eq_true_iff.mpr ⟨live,final⟩

def stalled : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,true),(3,false),(4,false)],
   [(1,true),(5,false),(6,false)],[(2,true),(7,false),(8,false)]] ++
   ([3,4,5,6,7,8] : List Nat).map (fun v => [(v,true),(9,true),(10+v,true)])

private abbrev before := initial stalled []

theorem simultaneous_control :
    repairStep (plan stalled []) before = before ∧ stalled.eval before.contains = false ∧
      stalled.eval (fun v => v != 0 && v != 3) = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

attribute [local irreducible] sourceImage Saturation.run Recovered.Witness.runRecovered runRecovered
  SharedBinaryProbeClosure.Witness.run SharedBinaryProbeClosure.Witness.Repair.run in
private theorem lift_gain {f : CNF Nat} (sat : f ∈ EUThreeSAT)
    (earlier : SharedBinaryProbeClosure.Witness.run (Barrier.source f) = none)
    (later : SharedBinaryProbeClosure.Witness.Repair.run (Barrier.source f) = some true) :
    Recovered.Witness.run (sourceImage f) = none ∧ run (sourceImage f) = some true := by
  have old : Recovered.Witness.runRecovered 0 (sourceImage f) = none :=
    (Recovered.Witness.runRecovered_sourceImage f).trans earlier
  have next : runRecovered 0 (sourceImage f) = some true :=
    (runRecovered_sourceImage f).trans later
  constructor
  · simpa only [Recovered.Witness.run,old,Option.orElse_none] using source_sat_unresolved sat
  · simp only [run,next,Option.orElse_some]

attribute [local irreducible] sourceImage SharedBinaryProbeClosure.Witness.run SharedBinaryProbeClosure.Witness.Repair.run in
theorem repaired_image_gain :
    Recovered.Witness.run (sourceImage fixture) = none ∧ run (sourceImage fixture) = some true := by
  have original : Barrier.source fixture = fixture := by decide +kernel
  have sat : fixture ∈ EUThreeSAT := ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),
    SharedBinaryProbeClosure.Witness.Repair.probe_sound repaired_core_sat⟩
  have accept : SharedBinaryProbeClosure.Witness.Repair.run fixture = some true := by
    simp only [SharedBinaryProbeClosure.Witness.Repair.run,repaired_core_sat,ite_true]
  exact lift_gain sat ((congrArg SharedBinaryProbeClosure.Witness.run original).trans prior_core_none)
    ((congrArg SharedBinaryProbeClosure.Witness.Repair.run original).trans accept)

#eval
  ((List.range 4).map (fun n => (covered fixture (rounds fixture [] n)).length),
   (covered stalled before).length, (covered stalled (repairStep (plan stalled []) before)).length)

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Repair.Controls
