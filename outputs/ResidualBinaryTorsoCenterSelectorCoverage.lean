import ResidualBinaryTorsoCenterSelectorNative
import ResidualBinaryTorsoCenterContractionCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector

open Cslib.Logic.PL Cslib.Complexity
open CenterContraction (changed control)

theorem compile_binary_iff (q : Query) : (∀ c ∈ compile q,c.length ≤ 2) ↔
    ∀ r ∈ q.1, if CenterContraction.touches q.2 r then
      CenterContraction.dropped q.2 r = true ∨ (remainder q.2 r).length ≤ 1
    else r.length ≤ 2 := by
  have row (r : Clause Nat) : (∀ c ∈ output q.2 (TwinCenters.center q) r,c.length ≤ 2) ↔
      (if CenterContraction.touches q.2 r then
        CenterContraction.dropped q.2 r = true ∨ (remainder q.2 r).length ≤ 1 else r.length ≤ 2) := by
    cases near : CenterContraction.touches q.2 r <;> cases low : CenterContraction.hit q.2 (false,true) r <;>
      cases high : CenterContraction.hit q.2 (true,false) r <;>
      simp [output,near,low,high,CenterContraction.dropped]
  constructor
  · intro width r hr
    exact (row r).mp fun c hc => width c (List.mem_flatMap.mpr ⟨r,hr,hc⟩)
  · intro tests c hc
    obtain ⟨r,hr,emit⟩ := List.mem_flatMap.mp hc
    exact (row r).mpr (tests r hr) c emit

theorem changed_selector_distinguishes :
    (∃ a, (compile changed).eval a = true ∧ a (TwinCenters.center changed) = false) ∧
    ¬ (∃ a, (compile changed).eval a = true ∧ a (TwinCenters.center changed) = true) :=
  ⟨(compile_phase changed (by decide) false).mpr CenterContraction.changed_distinct_only_one.1,
    fun h => CenterContraction.changed_distinct_only_one.2 ((compile_phase changed (by decide) true).mp h)⟩

theorem changed_still_has_equal_phase : CenterContraction.hasGuard changed = false ∧ admits changed (false,false) :=
  ⟨rfl,⟨fun v => v == 1,rfl,rfl,rfl⟩⟩

def recovered : Query := (changed.1 ++ [CenterContraction.link changed.2 0],changed.2)

def matched : Query := (control.1 ++ [CenterContraction.link control.2 0],control.2)

private def shared : CNF Nat := [[(0,false)]] ++ Guards.screen (0,1) true

theorem recovered_same_support : matched.1.map (List.map Prod.fst) = recovered.1.map (List.map Prod.fst) := rfl

theorem recovered_old_refuses : CenterContraction.strip recovered = none := rfl

theorem recovered_eligible : eligible recovered = true := rfl

theorem recovered_selected : select recovered.1 = some recovered.2 := rfl

theorem recovered_old_entry_declines : CenterContraction.solve recovered.1 = none := by
  have miss : CenterContraction.plan recovered.1 = none := rfl
  simp [CenterContraction.solve,miss]

theorem matched_compiles : compile matched = shared := rfl

theorem recovered_compiles : compile recovered = shared ++ [[(TwinCenters.center recovered,false),(0,true)]] := rfl

theorem recovered_exact : (compile recovered).Satisfiable ↔ recovered.1.Satisfiable :=
  compile_guarded recovered (by decide) ((eligible_exact recovered).mp recovered_eligible).2

theorem recovered_sat : (compile recovered).Satisfiable := ⟨fun v => v == 1,rfl⟩

open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay

theorem sweep_solves_binary (body : CNF Nat) (width : ∀ c ∈ body,c.length ≤ 2) :
    Articulation.Contraction.Sweep.solve body = some (TwoSAT.solve body) := by
  have checked : (body.all fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have gate : TwoTerminal.finishBinary body = some (TwoSAT.solve body) := by
    change (if (body.all fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve body) else none) = _
    rw [ite_eq_left checked]
  have covering : CoveringPhases.solve body = some (TwoSAT.solve body) := by
    simp only [CoveringPhases.solve,gate]
  exact Articulation.Contraction.Sweep.solve_retains (Cycle.MixedCover.solve_retains
    (Mixed.solve_retains (CoveringPhases.PairSearch.ComponentSearch.solve_retains
      (CoveringPhases.Components.solve_retains covering))))

theorem solve_of_selected_binary {f : CNF Nat} {p : Pins} (selected : select f = some p)
    (width : ∀ c ∈ compile (f,p),c.length ≤ 2) : solve f = some (TwoSAT.solve (compile (f,p))) := by
  simpa only [solve,selected,Option.bind_some] using sweep_solves_binary (compile (f,p)) width

theorem recovered_new_entry_accepts : solve recovered.1 = some true := by
  have checked : ((compile recovered).all fun c => decide (c.length ≤ 2)) = true := rfl
  have width (c : Clause Nat) (hc : c ∈ compile recovered) : c.length ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp checked c hc)
  have result : solve recovered.1 = some (TwoSAT.solve (compile recovered)) :=
    solve_of_selected_binary recovered_selected width
  rw [(solve_exact result).mpr (recovered_exact.mp recovered_sat)] at result
  exact result

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath

theorem paired_compiles_to_guard (p : Located) :
    TwoCut.CenterSelector.compile (pairedGuardQuery p) = guarded p true :=
  TwoCut.CenterSelector.agrees_with_strip (TwoCut.CenterContraction.strip_paired (TwoCut.Guards.attach (asQuery p) true))

theorem P_eq_NP_if_joint_remainder_solver_total
    (total : ∀ p, Admissible p → (Articulation.Contraction.Sweep.solve (TwoCut.CenterSelector.compile (pairedGuardQuery p))).isSome = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (Articulation.Contraction.Sweep.solve f).getD false
  have cost : ComputableInPolyTime answer encCNF encBool :=
    optionGetDWithInput Articulation.Contraction.Sweep.solve_poly (const false)
  apply P_eq_NP_of_guarded_solver answer cost _ enc
  intro p hp
  have covered := total p hp
  rw [paired_compiles_to_guard] at covered
  cases h : Articulation.Contraction.Sweep.solve (guarded p true) with
  | none => simp [h] at covered
  | some b => simpa only [answer,h,Option.getD_some] using Articulation.Contraction.Sweep.solve_exact h

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
