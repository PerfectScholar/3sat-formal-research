import ResidualWidePairSupport
import ResidualLinearAnchoredPairControls
import ResidualTwoWideBinaryClosureBarrier

namespace CanonicalResidual.WidePairSupport.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe.Controls
  (barrier barrier_linear barrier_pins_impossible remaining residual_parts tails pins)

set_option maxHeartbeats 1750000
set_option maxRecDepth 15000

theorem remaining_unsat : ¬ (remaining false).Satisfiable := by
  rintro ⟨a,ha⟩
  apply barrier_pins_impossible
  unfold remaining at ha
  rw [CNF.eval_restrict] at ha
  exact ⟨Function.update a 24 true,ha⟩

theorem three_wide_refuted : rejects (remaining false) = true := by
  let r : Clause Nat := [(2,true),(4,false),(8,false)]
  let s : Clause Nat := [(3,true),(12,false),(16,false)]
  let t : Clause Nat := [(2,false),(3,false),(20,false)]
  have eq := residual_parts false
  have first : r ∈ wideRows (remaining false) := by rw [eq.2.2]; decide
  have second : s ∈ wideRows (remaining false) := by rw [eq.2.2]; decide
  have last : t ∈ wideRows (remaining false) := by rw [eq.2.2]; decide
  apply rejects_three first second last
  rw [eq.2.1]
  exact eq.1 ▸ remaining_unsat

theorem raw_previous_fixed : TwoWideBinaryClosure.closedFormula (barrier false) = barrier false :=
  TwoWideBinaryClosure.linear_closedFormula (barrier_linear false)

theorem guard_supported (hit : learns (barrier false) [(0,true),(1,true)] = true) :
    [(0,true),(1,true)] ∈ learned (barrier false) := by
  have offer : ([(0,true),(1,true)] : Clause Nat) ∈ TwoClauseConsequences.candidates (barrier false) := by
    decide +kernel
  exact List.mem_filter.mpr ⟨offer,hit⟩

theorem pinned_snapshot (flipped : Bool) : unitPrep ((barrier flipped).restrictList pins) = remaining flipped := by
  cases flipped <;> decide +kernel

theorem raw_clause_learned : [(0,true),(1,true)] ∈ learned (barrier false) := by
  apply guard_supported
  change rejects (unitPrep ((barrier false).restrictList pins)) = true
  rw [pinned_snapshot]
  exact three_wide_refuted

private def colorName (v : Fin 4) (c : Fin 3) : Nat := 3*v.val+c.val

private def colorRow (v : Fin 4) : Clause Nat :=
  (List.finRange 3).map fun c => (colorName v c,true)

private def edge (v w : Fin 4) (c : Fin 3) : Clause Nat :=
  [(colorName v c,false),(colorName w c,false)]

private def fourFrame : CNF Nat := (List.finRange 4).flatMap fun v =>
  (List.finRange 4).flatMap fun w => if v = w then [] else (List.finRange 3).map (edge v w)

def fourChoices : CNF Nat := fourFrame ++ (List.finRange 4).map colorRow

theorem fourChoices_unsat : ¬ fourChoices.Satisfiable := by
  rintro ⟨a,model⟩
  have select (v : Fin 4) : ∃ c : Fin 3,a (colorName v c) = true := by
    have seen : colorRow v ∈ fourChoices := List.mem_append_right _
      (List.mem_map.mpr ⟨v,by simp,rfl⟩)
    obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ seen)
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
    exact ⟨c,hit⟩
  choose color yes using select
  have distinct : Function.Injective color := by
    intro v w same
    by_contra different
    have e : edge v w (color v) ∈ fourChoices := by
      apply List.mem_append_left _
      apply List.mem_flatMap.mpr
      refine ⟨v,by simp,List.mem_flatMap.mpr ⟨w,by simp,?_⟩⟩
      rw [ite_eq_right different]
      exact List.mem_map.mpr ⟨color v,by simp,rfl⟩
    have clean := (CNF.eval_eq_true_iff ..).mp model _ e
    have other : a (colorName w (color v)) = true := same.symm ▸ yes w
    simp [edge,Clause.eval,Literal.eval,yes v,other] at clean
  have count := Fintype.card_le_of_injective color distinct
  simp at count

def verify : IO Unit := do
  let f := remaining false
  let g := remaining true
  let q : Clause Nat := [(0,true),(1,true)]
  let no := rejects f
  let yes := rejects g
  let mark := learns (barrier false) q
  let noMark := learns (barrier true) q
  let first := prepare fourChoices
  let closed := close first.2.1 first.2.2
  if !no || yes || !mark || noMark then
    throw (IO.userError s!"Path-support sign comparison failed: {repr (no,yes,mark,noMark)}")
  if first.1 || closed != first.2.2 || misses first.2.1.1 closed then
    throw (IO.userError "The four-row obstruction was expected to keep all its starting pairs")
  IO.println s!"Three-row control: refuted {no}; one-sign SAT control: refuted {yes}; raw two-pin clause learned {mark}/{noMark}"
  IO.println s!"Four-row obstruction: {closed.length} edges remain unchanged and the local test stays open"

#eval verify

end CanonicalResidual.WidePairSupport.Replay
