import ResidualPhaseRelativeBorderPool
import ResidualPhaseHullSplitExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Pool

open Cslib.Logic.PL
open TwoTerminal (localRows)

private def border : Border := (0,1,2)

private def inner (sign : Bool) : Nat := if sign then 3 else 4

private def gadget (sign : Bool) : CNF Nat :=
  [[(0,true),(1,true),(inner sign,true)],[(0,true),(2,sign),(inner sign,false)]]

private def fixture : CNF Nat := gadget true ++ gadget false

private def solo (sign : Bool) : Region := (border,[inner sign])

private theorem border_listed : border ∈ Search.borders fixture := by decide

theorem example_components : Search.interiors fixture border = [[3],[4]] := by decide

private theorem solo_rows (sign : Bool) : localRows fixture (solo sign).2 = gadget sign := by
  cases sign <;> rfl

private theorem pin_gadget (sign : Bool) (s : Phase) : pin (gadget sign) border s =
    (if s.1 || s.2.1 then [] else [[(inner sign,true)]]) ++
      (if s.1 || (s.2.2 == sign) then [] else [[(inner sign,false)]]) := by
  rcases s with ⟨x,y,z⟩
  cases sign <;> cases x <;> cases y <;> cases z <;> rfl

private theorem empty_sat : CNF.Satisfiable ([] : CNF Nat) := ⟨fun _ => false,rfl⟩

private theorem single_sat (v : Nat) (sign : Bool) : CNF.Satisfiable ([[(v,sign)]] : CNF Nat) := by
  refine ⟨fun _ => sign,?_⟩
  simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem opposite_unsat (v : Nat) : ¬ CNF.Satisfiable ([[(v,true)],[(v,false)]] : CNF Nat) := by
  rintro ⟨a,model⟩
  simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model

private theorem gadget_sat (sign : Bool) (s : Phase) : (pin (gadget sign) border s).Satisfiable ↔
    (s.1 || (s.2.1 || (s.2.2 == sign))) = true := by
  rw [pin_gadget]
  rcases s with ⟨x,y,z⟩
  cases sign <;> cases x <;> cases y <;> cases z <;> simp [empty_sat,single_sat,opposite_unsat]

private theorem gadget_ready (sign : Bool) (s : Phase) : (HullSplit.solve (pin (gadget sign) border s)).isSome = true := by
  rw [pin_gadget]
  apply HullSplit.all_rows_share_total (v := inner sign)
  · rcases s with ⟨x,y,z⟩
    cases sign <;> cases x <;> cases y <;> cases z <;> simp
  · rcases s with ⟨x,y,z⟩
    cases sign <;> cases x <;> cases y <;> cases z <;> simp

private theorem gadget_answer (sign : Bool) (s : Phase) : HullSplit.solve (pin (gadget sign) border s) =
    some (s.1 || (s.2.1 || (s.2.2 == sign))) := by
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (gadget_ready sign s)
  rw [hit,Bool.eq_iff_iff.mpr ((HullSplit.solve_exact hit).trans (gadget_sat sign s))]

private theorem solo_live (sign : Bool) (s : Phase) : live fixture (solo sign) s = true := by
  have distinct : Distinct (solo sign).1 := by simp [solo,border,Distinct]
  have empty : core fixture (solo sign) = [] := by cases sign <;> rfl
  apply (live_iff distinct).mpr
  refine ⟨patch (solo sign).1 (fun _ => false) s,?_,phase_patch distinct s _⟩
  rw [empty]
  rfl

private theorem solo_answers (sign : Bool) : phaseAnswers fixture (solo sign) =
    phases.map (fun s => (s,some (s.1 || (s.2.1 || (s.2.2 == sign))))) := by
  have all : phases.filter (live fixture (solo sign)) = phases := List.filter_eq_self.mpr (fun s _ => solo_live sign s)
  rw [phaseAnswers,all]
  apply List.map_congr_left
  intro s _
  rw [solo_rows]
  exact congrArg (s, ·) (gadget_answer sign s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem example_single_refuses (sign : Bool) : Minimum.reduce fixture (solo sign) = none := by
  have no : summarize fixture (solo sign) = none := by
    rw [summarize,solo_answers]
    cases sign <;> decide
  have empty : Minimum.minimum fixture (solo sign) = none := by
    cases h : Minimum.minimum fixture (solo sign) with
    | none => rfl
    | some g =>
      have ok := (Minimum.minimum_iff (f := fixture) (q := solo sign)).mp (by rw [h]; rfl)
      rw [no] at ok
      contradiction
  simp [Minimum.reduce,empty]

theorem example_all_singles_refuse {i : List Nat} (used : i ∈ Search.interiors fixture border) :
    Minimum.reduce fixture (border,i) = none := by
  rw [example_components] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact example_single_refuses true
  · exact example_single_refuses false

private theorem formulas_exact : formulas fixture border = [gadget true,gadget false] := by
  rw [formulas,example_components]
  exact congrArg₂ (fun a b : CNF Nat => [a,b]) (solo_rows true) (solo_rows false)

theorem example_intersection (s : Phase) : entry border s (formulas fixture border) = some (s.1 || s.2.1) := by
  rw [entry,formulas_exact,List.map_cons,List.map_cons,List.map_nil,gadget_answer,gadget_answer]
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

private theorem pooled_answers : answers fixture border = phases.map (fun s => (s,some (s.1 || s.2.1))) := by
  have all : phases.filter (feasible fixture border) = phases := List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [answers,answersUsing,all]
  simp only [example_intersection]

private def pair : CNF Nat := [[(0,true),(1,true)]]

set_option maxRecDepth 4096 in
theorem example_pool_reduces : (reduce fixture border).isSome = true := by
  apply reduce_iff.mpr
  refine ⟨?_,pair,by simp [WidthTwo,pair,border,names],?_,by decide⟩
  · intro e he
    rw [pooled_answers] at he
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
    rfl
  · rw [pooled_answers]
    intro s v used
    obtain ⟨t,_,he⟩ := List.mem_map.mp used
    obtain ⟨rfl,both⟩ := Prod.mk.inj he
    rw [← Option.some.inj both]
    rcases t with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> rfl

theorem example_pool_detects : (detect fixture).isSome = true := by
  obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp example_pool_reduces
  exact detect_complete border_listed hit

theorem example_pool_decides : decideAt fixture border = some true := by
  rw [decideAt,pooled_answers]
  rfl

theorem example_full_exterior_prunes : queries fixture border = 16 ∧
    queries (fixture ++ [[(0,false),(1,false),(2,false)]]) border = 14 := by decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.Pool
