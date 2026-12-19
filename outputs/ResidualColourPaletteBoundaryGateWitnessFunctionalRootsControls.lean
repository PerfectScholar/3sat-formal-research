import ResidualColourPaletteBoundaryGateWitnessFunctionalRootsSolver
import ResidualColourPaletteBoundaryGateWitnessFunctionalReachControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Controls

open Cslib.Logic.PL Cslib.Complexity
open Support (Scope)
open FunctionalReach.Controls (rows source sameColor differentColor denial cut_model)

set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

def cut : CNF Nat := source true true

def shifted (u v offset : Nat) : CNF Nat := (List.range 3).map fun c => denial u v c ((c+offset)%3)

def refuted : CNF Nat := rows ++ sameColor 0 1 ++ sameColor 2 3 ++
  differentColor 0 3 ++ shifted 0 2 1 ++ shifted 1 3 2

def cutScope : Scope := preparedScope (WitnessSplit.prepare cut)

def refutedScope : Scope := preparedScope (WitnessSplit.prepare refuted)

theorem previous_cut_declines : FunctionalReach.attempt (WitnessSplit.prepare cut) = none :=
  FunctionalReach.Controls.cut_entry_declines

theorem cut_requirements : required cutScope =
    [([(0,true),(1,true),(2,true)],0), ([(6,true),(7,true),(8,true)],2)] := by decide +kernel

theorem refuted_requirements : required refutedScope = required cutScope := by decide +kernel

theorem cut_needs_two {ds : List Row} (subset : ds ⊆ cutScope.2.zipIdx)
    (covered : Covers (reachTable cutScope) cutScope.2.zipIdx ds) : 2 ≤ ds.length := by
  have bound := required_minimum subset covered
  rwa [cut_requirements] at bound

private theorem cut_base_flag : (WitnessSplit.prepare cut).1 = false := by decide +kernel

private theorem refuted_base_flag : (WitnessSplit.prepare refuted).1 = false := by decide +kernel

theorem cut_two_wide_rows : (PairCover.extras (foldCNF cut)).length = 2 := by
  have route : foldCNF cut = fold cutScope := by simp [foldCNF,foldPrepared,cut_base_flag,cutScope]
  rw [route,fold_extras,cut_requirements]
  decide

theorem refuted_two_wide_rows : (PairCover.extras (foldCNF refuted)).length = 2 := by
  have route : foldCNF refuted = fold refutedScope := by simp [foldCNF,foldPrepared,refuted_base_flag,refutedScope]
  rw [route,fold_extras,refuted_requirements,cut_requirements]
  decide

theorem cut_solved : run cut = some true := by
  have sat := (foldCNF_exact cut).mpr ⟨_,cut_model⟩
  have allow : PairCover.check (foldCNF cut) = false :=
    Bool.eq_false_iff.mpr (fun hit => PairCover.check_sound hit sat)
  simp [run,solveFolded,cut_two_wide_rows,allow]

private theorem forbidden {a : Nat → Bool} {u v p q : Nat} (model : refuted.eval a = true)
    (row : denial u v p q ∈ refuted) (left : a (FunctionalReach.Controls.key u p) = true) (right : a (FunctionalReach.Controls.key v q) = true) : False := by
  have bad := (CNF.eval_eq_true_iff ..).mp model _ row
  simp [denial,Clause.eval_cons,Clause.eval_nil,Literal.eval,left,right] at bad

private theorem chooseColor {a : Nat → Bool} (model : refuted.eval a = true) (u : Fin 4) :
    ∃ c : Fin 3,a (FunctionalReach.Controls.key u.val c.val) = true := by
  have selected : (List.range 3).map (fun k => (FunctionalReach.Controls.key u.val k,true)) ∈ rows :=
    List.mem_map_of_mem (List.mem_range.mpr u.isLt)
  have included : (List.range 3).map (fun k => (FunctionalReach.Controls.key u.val k,true)) ∈ refuted := by
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ selected))))
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ included)
  obtain ⟨c,within,rfl⟩ := List.mem_map.mp hl
  exact ⟨⟨c,List.mem_range.mp within⟩,on⟩

private theorem same_color {a : Nat → Bool} {u v : Nat} (model : refuted.eval a = true)
    (included : sameColor u v ⊆ refuted) (p q : Fin 3)
    (left : a (FunctionalReach.Controls.key u p.val) = true) (right : a (FunctionalReach.Controls.key v q.val) = true) : p = q := by
  by_contra different
  have unequal : q.val ≠ p.val := fun eq => different (Fin.val_injective eq.symm)
  have row : denial u v p.val q.val ∈ sameColor u v := List.mem_flatMap.mpr
    ⟨p.val,List.mem_range.mpr p.isLt,List.mem_map_of_mem
      (List.mem_filter.mpr ⟨List.mem_range.mpr q.isLt,by simp [unequal]⟩)⟩
  exact forbidden model (included row) left right

theorem refuted_unsatisfiable : ¬ refuted.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨c₀,h₀⟩ := chooseColor model 0
  obtain ⟨c₁,h₁⟩ := chooseColor model 1
  obtain ⟨c₂,h₂⟩ := chooseColor model 2
  obtain ⟨c₃,h₃⟩ := chooseColor model 3
  have left : c₀ = c₁ := same_color (u := 0) (v := 1) model (by intro r hr; simp [refuted,hr]) _ _ h₀ h₁
  have right : c₂ = c₃ := same_color (u := 2) (v := 3) model (by intro r hr; simp [refuted,hr]) _ _ h₂ h₃
  subst c₁
  subst c₃
  have possibilities : c₂.val = c₀.val ∨ c₂.val = (c₀.val+1)%3 ∨ c₂.val = (c₀.val+2)%3 := by
    have h₀ := c₀.isLt
    have h₂ := c₂.isLt
    omega
  rcases possibilities with match_ | shiftedOnce | shiftedTwice
  · have row : denial 0 3 c₀.val c₂.val ∈ differentColor 0 3 := by
      rw [match_]
      exact List.mem_map_of_mem (List.mem_range.mpr c₀.isLt)
    exact forbidden (u := 0) (v := 3) model (by simp [refuted,row]) h₀ h₃
  · have row : denial 0 2 c₀.val c₂.val ∈ shifted 0 2 1 := by
      rw [shiftedOnce]
      exact List.mem_map_of_mem (List.mem_range.mpr c₀.isLt)
    exact forbidden (u := 0) (v := 2) model (by simp [refuted,row]) h₀ h₂
  · have row : denial 1 3 c₀.val c₂.val ∈ shifted 1 3 2 := by
      rw [shiftedTwice]
      exact List.mem_map_of_mem (List.mem_range.mpr c₀.isLt)
    exact forbidden (u := 1) (v := 3) model (by simp [refuted,row]) h₁ h₃

theorem refuted_solved : run refuted = some false := by
  have rejects := (pair_check_exact_if_short (f := foldCNF refuted) (by rw [refuted_two_wide_rows])).mpr
    (fun sat => refuted_unsatisfiable ((foldCNF_exact refuted).mp sat))
  simp [run,solveFolded,refuted_two_wide_rows,rejects]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Controls
