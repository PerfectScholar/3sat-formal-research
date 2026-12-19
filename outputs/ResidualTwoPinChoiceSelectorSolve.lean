import ResidualTwoPinChoiceSelectorShort

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
  (combine combine_exact combine_known)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

abbrev Prepared := Selectors × List Gated

def fromBank (s : Selectors) (bank : Bank) : Option Prepared :=
  if separates s bank.2 then some (s,bank.2) else none

def prepareLayout (g : CNF Nat) (d : Layout) : Option Prepared :=
  (planLayout g d).bind (fromBank d.1.2)

def prepare (g : CNF Nat) : Option Prepared := (discover g).bind (prepareLayout g)

private theorem bank_switches {g : CNF Nat} {d : Layout} {bank : Bank}
    (found : planLayout g d = some bank) : bank.1 = switchesOf d.1.2 := by
  let ctx := switchesOf d.1.2
  let gs := readBank d
  change (if check g ctx gs then some (ctx,gs) else none) = some bank at found
  split at found
  · obtain rfl := Option.some.inj found
    rfl
  · contradiction

theorem prepare_exact {g : CNF Nat} {p : Prepared} (found : prepare g = some p) (pins : Pins) :
    (g ++ unitRows pins : CNF Nat).Satisfiable ↔ ∃ f ∈ tasks p.1 p.2 pins,f.Satisfiable := by
  unfold prepare at found
  cases layout : discover g with
  | none => simp [layout] at found
  | some d =>
    rw [layout,Option.bind_some] at found
    unfold prepareLayout at found
    cases checked : planLayout g d with
    | none => simp [checked] at found
    | some bank =>
      rw [checked,Option.bind_some] at found
      unfold fromBank at found
      split at found
      · rename_i good
        obtain rfl := Option.some.inj found
        have planHit : plan g = some bank := by simp only [plan,layout,Option.bind_some,checked]
        have exactContract := plan_exact planHit pins
        rw [bank_switches checked] at exactContract
        exact exactContract.trans (tasks_exact good pins)
      · contradiction

def solveTasks (fs : List (CNF Nat)) : Option Bool := combine (fs.map decideSource)

theorem solveTasks_exact {fs : List (CNF Nat)} {b : Bool} (hit : solveTasks fs = some b) :
    b = true ↔ ∃ f ∈ fs,f.Satisfiable := by
  constructor
  · intro yes
    obtain ⟨f,used,found⟩ := List.mem_map.mp ((combine_exact hit).mp yes)
    exact ⟨f,used,(decideSource_exact found).mp rfl⟩
  · rintro ⟨f,used,good⟩
    cases checked : decideSource f with
    | none => exact combine_known hit (List.mem_map.mpr ⟨f,used,checked⟩)
    | some reply =>
      have yes := (decideSource_exact checked).mpr good
      exact (combine_exact hit).mpr (List.mem_map.mpr ⟨f,used,yes ▸ checked⟩)

def ask (p : Prepared) (pins : Pins) : Option Bool := solveTasks (tasks p.1 p.2 pins)

def run (q : CNF Nat × Pins) : Option Bool := (prepare q.1).bind fun p => ask p q.2

theorem run_exact {q : CNF Nat × Pins} {b : Bool} (found : run q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold run at found
  cases chosen : prepare q.1 with
  | none => simp [chosen] at found
  | some p =>
    rw [chosen,Option.bind_some] at found
    exact (solveTasks_exact found).trans (prepare_exact chosen q.2).symm

def runBatch (q : CNF Nat × List Pins) : Option (List (Option Bool)) :=
  (prepare q.1).map fun p => q.2.map (ask p)

theorem runBatch_agrees {q : CNF Nat × List Pins} {answers : List (Option Bool)}
    (found : runBatch q = some answers) : answers = q.2.map (fun pins => run (q.1,pins)) := by
  unfold runBatch at found
  cases chosen : prepare q.1 with
  | none => simp [chosen] at found
  | some p =>
    rw [chosen,Option.map_some] at found
    obtain rfl := Option.some.inj found
    simp only [run,chosen,Option.bind_some]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
