import ResidualScopeExteriorRecognition

/-! A Boolean AND gate has a universal singleton scope and a full first-moment hull. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Examples

open Cslib.Logic.PL
open MomentBall (frame decode degreeHull finiteFalsifiers)
open Partial (supportRow)
open MomentCofactor (Polynomial eval)

def gate : CNF Nat :=
  [[(0,false),(1,false),(2,true)],[(0,true),(2,false)],[(1,true),(2,false)]]

theorem gate_eval (a : Nat → Bool) : gate.eval a = (a 2 == (a 0 && a 1)) := by
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [gate,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z]

theorem gate_scope : Universal gate [2] := by
  intro a
  refine ⟨fun _ => a 0 && a 1,?_⟩
  rw [gate_eval]
  simp [blend]

theorem gate_found : ∃ x, solve 1 gate = some x := by
  have wide : WidthThree gate := (widthCheck_exact gate).mp (by decide +kernel)
  have live : ([2] : List Nat) ⊆ gate.distinctVars := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    decide +kernel
  exact solve_complete wide (by decide) live gate_scope

private abbrev I := Fin (frame gate).length

private instance : NeZero (frame gate).length := ⟨by decide +kernel⟩

private theorem all_positions (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide +kernel

theorem gate_first_hull_full : degreeHull 1 gate = ⊤ := by
  by_contra proper
  obtain ⟨p,low,zero,t,hit⟩ := (MomentCofactor.certificate_iff_proper_hull (finiteFalsifiers gate)).mpr proper
  have bad2 : gate.eval (decode gate (supportRow ({2} : Finset I))) = false := by decide +kernel
  have bad02 : gate.eval (decode gate (supportRow ({0,2} : Finset I))) = false := by decide +kernel
  have bad12 : gate.eval (decode gate (supportRow ({1,2} : Finset I))) = false := by decide +kernel
  have bad01 : gate.eval (decode gate (supportRow ({0,1} : Finset I))) = false := by decide +kernel
  have sets2 : ({2} : Finset I).powerset = {∅,{2}} := by decide +kernel
  have sets02 : ({0,2} : Finset I).powerset = {∅,{0},{2},{0,2}} := by decide +kernel
  have sets12 : ({1,2} : Finset I).powerset = {∅,{1},{2},{1,2}} := by decide +kernel
  have sets01 : ({0,1} : Finset I).powerset = {∅,{0},{1},{0,1}} := by decide +kernel
  have high02 := low ({0,2} : Finset I) (by decide)
  have high12 := low ({1,2} : Finset I) (by decide)
  have high01 := low ({0,1} : Finset I) (by decide)
  have z2 : p ∅ + p {2} = 0 := by
    simpa [eval,sets2] using zero {2} bad2
  have z02 : p ∅ + (p {0} + p {2}) = 0 := by
    simpa (disch := decide) [eval,sets02,Finset.sum_insert,high02] using zero {0,2} bad02
  have z12 : p ∅ + (p {1} + p {2}) = 0 := by
    simpa (disch := decide) [eval,sets12,Finset.sum_insert,high12] using zero {1,2} bad12
  have z01 : p ∅ + (p {0} + p {1}) = 0 := by
    simpa (disch := decide) [eval,sets01,Finset.sum_insert,high01] using zero {0,1} bad01
  have one0 : p {0} = 0 := by
    rw [show p ∅ + (p {0} + p {2}) = p {0} + (p ∅ + p {2}) by abel,z2,add_zero] at z02
    exact z02
  have one1 : p {1} = 0 := by
    rw [show p ∅ + (p {1} + p {2}) = p {1} + (p ∅ + p {2}) by abel,z2,add_zero] at z12
    exact z12
  have empty : p ∅ = 0 := by simpa [one0,one1] using z01
  have one2 : p {2} = 0 := by simpa [empty] using z2
  have vanishes : p = 0 := by
    funext s
    by_cases large : 1 < s.card
    · exact low s large
    · by_cases none : s = ∅
      · exact none ▸ empty
      · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr none)
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
        rcases all_positions i with rfl | rfl | rfl
        · exact one0
        · exact one1
        · exact one2
  simp [vanishes,eval] at hit

theorem unique_forces_full_scope {f : CNF Nat} {s : List Nat} (unique : f.modelCount = 1)
    (cover : Universal f s) : f.distinctVars ⊆ s := by
  intro v live
  by_contra absent
  obtain ⟨model,_,only⟩ := CNF.modelCount_eq_one_iff.mp unique
  obtain ⟨x,yes⟩ := cover (fun _ => !(model v))
  have eq := only _ yes v (CNF.mem_distinctVars.mp live)
  simp [blend,absent] at eq

theorem unique_solve_none {f : CNF Nat} {d : Nat} (unique : f.modelCount = 1)
    (small : d < f.numVars) : solve d f = none := by
  cases answer : solve d f with
  | none => rfl
  | some x =>
    obtain ⟨s,found,_⟩ := Option.bind_eq_some_iff.mp answer
    obtain ⟨_,bound,_,cover⟩ := find_sound found
    have needed := unique_forces_full_scope unique cover
    have supports : f.distinctVars.toFinset ⊆ s.toFinset := by
      intro v seen
      exact List.mem_toFinset.mpr (needed (List.mem_toFinset.mp seen))
    have all := (Finset.card_le_card supports).trans ((List.toFinset_card_le s).trans bound)
    have size : f.distinctVars.toFinset.card = f.numVars := by
      change f.distinctVars.toFinset.card = f.vars.toFinset.card
      rw [CNF.distinctVars_toFinset]
    rw [size] at all
    omega

end CanonicalResidual.PinSummary.ExteriorScope.Examples
