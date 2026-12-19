import ResidualColourSquareParityNative
import ResidualColourLayerWindingControls

namespace CanonicalResidual.ColourApexFold.SquareParity.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.ColourApexFold.LayerWinding.Controls
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

def reversed (g : Graph) : Graph := (g.1.reverse,g.2.reverse)

theorem reversed_same (g : Graph) : rejects (reversed g) = rejects g := by
  apply rejects_same_graph
  · intro u
    exact List.mem_reverse
  · intro u v
    apply Bool.eq_iff_iff.mpr
    simp only [adjacent_iff,reversed,List.mem_reverse]

def sevenReversedRaw : CNF Nat := ColourApexFold.Controls.graphRaw (reversed seven)
def fiveReversedRaw : CNF Nat := ColourApexFold.Controls.graphRaw (reversed five)

theorem seven_square_count : (squares seven).length = 21 := by decide +kernel
theorem five_square_count : (squares five).length = 25 := by decide +kernel

private def addRows (rows : XORSAT.System) : AffineEquation Nat :=
  ⟨rows.flatMap AffineEquation.vars,(rows.map AffineEquation.rhs).sum⟩

private theorem added_holds {rows : XORSAT.System} {model : Nat → Bool}
    (fits : rows.Holds model) : (addRows rows).Holds model := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    have head : (row.vars.map model).sum = row.rhs := fits row List.mem_cons_self
    have rest : (((tail.flatMap AffineEquation.vars).map model).sum) =
        (tail.map AffineEquation.rhs).sum := ih (fun e used => fits e (List.mem_cons_of_mem _ used))
    change (((row.vars ++ tail.flatMap AffineEquation.vars).map model).sum) =
      (row.rhs :: tail.map AffineEquation.rhs).sum
    simp only [List.map_append,List.sum_append,List.sum_cons,head,rest]

private def cancels (e : AffineEquation Nat) : Bool :=
  (XORSAT.labels [e]).all (fun v => !XORSAT.coefficient e.vars v)

private theorem zero_dot (names : List Nat) (coeffs model : Nat → Bool)
    (zero : ∀ v ∈ names, coeffs v = false) :
    XORSAT.Dense.dot (names.map coeffs) (names.map model) = false := by
  induction names with
  | nil => rfl
  | cons v rest ih =>
    have head := zero v List.mem_cons_self
    have tail := ih (fun w used => zero w (List.mem_cons_of_mem _ used))
    simp only [List.map_cons,XORSAT.Dense.dot,head,tail]
    cases model v <;> rfl

private theorem rejects_by_sum {g : Graph} (ones : (addRows (system g)).rhs = true)
    (even : cancels (addRows (system g)) = true) : rejects g = true := by
  let e := addRows (system g)
  have bad : ¬ XORSAT.Satisfiable (system g) := by
    rintro ⟨model,good⟩
    have hold : (e.vars.map model).sum = e.rhs := added_holds good
    have all : ∀ v ∈ XORSAT.labels [e],XORSAT.coefficient e.vars v = false := by
      intro v used
      have zero : (!XORSAT.coefficient e.vars v) = true := List.all_eq_true.mp even v used
      simpa only [Bool.not_eq_true'] using zero
    have cumulative := XORSAT.dot_compile_row [e] e (by simp) model
    rw [zero_dot _ _ _ all,hold,ones] at cumulative
    contradiction
  have fail : XORSAT.solve (system g) = false :=
    Bool.eq_false_iff.mpr (fun yes => bad ((XORSAT.solve_eq_true_iff _).mp yes))
  simp only [rejects,fail,Bool.not_false]

theorem seven_rejects : rejects seven = true := rejects_by_sum (by decide +kernel) (by decide +kernel)
theorem five_rejects : rejects five = true := rejects_by_sum (by decide +kernel) (by decide +kernel)

private theorem read_seven : readGraph (Raw.decode sevenReversedRaw) = some (reversed seven) := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem read_five : readGraph (Raw.decode fiveReversedRaw) = some (reversed five) := by
  apply beq_iff_eq.mp
  decide +kernel

theorem seven_reversed_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width sevenReversedRaw = some false := by
  simp only [solveCNF,attempt,read_seven,reversed_same,seven_rejects,ite_true,Option.orElse_some]

theorem five_reversed_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width fiveReversedRaw = some false := by
  simp only [solveCNF,attempt,read_five,reversed_same,five_rejects,ite_true,Option.orElse_some]

theorem seven_reversed_old_unresolved : LayerWinding.attempt (Raw.decode sevenReversedRaw) = none := by
  have old : LayerWinding.rejects (reversed seven) = false := by decide +kernel
  simp only [LayerWinding.attempt,read_seven,old,Bool.false_eq_true,ite_false]

theorem five_reversed_old_unresolved : LayerWinding.attempt (Raw.decode fiveReversedRaw) = none := by
  have old : LayerWinding.rejects (reversed five) = false := by decide +kernel
  simp only [LayerWinding.attempt,read_five,old,Bool.false_eq_true,ite_false]

theorem seven_open_consistent : XORSAT.solve (system sevenOpen) = true :=
  (XORSAT.solve_eq_true_iff _).mpr (system_has_model seven_open_colourable)

theorem five_open_consistent : XORSAT.solve (system fiveOpen) = true :=
  (XORSAT.solve_eq_true_iff _).mpr (system_has_model five_open_colourable)

def terminals (i : Fin 6) : Edge :=
  ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List Edge)[i.val]?.getD (0,0)

def privateStart (i : Fin 6) : Nat := 4+3*i.val

def piece (i : Fin 6) : List Edge :=
  let u := (terminals i).1
  let v := (terminals i).2
  let a := privateStart i
  [(u,a+1),(u,a+2),(a,a+1),(a,a+2),(a+1,a+2),(a,v)]

def paddedComplete : Graph := (List.range 22,(List.finRange 6).flatMap piece)

private theorem same_of_diamond {a b c d : Fin 3}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : a = b := by
  revert ac ad bc bd cd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem four_distinct_impossible {a b c d : Fin 3}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  revert ab ac ad bc bd cd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem piece_scoped (i : Fin 6) :
    (piece i).all (fun e => paddedComplete.1.contains e.1 && paddedComplete.1.contains e.2) = true := by
  revert i
  decide +kernel

theorem padded_forces_edge {paint : Nat → Fin 3} (fit : Proper paddedComplete paint) (i : Fin 6) :
    paint (terminals i).1 ≠ paint (terminals i).2 := by
  have distinct (e : Edge) (used : e ∈ piece i) : paint e.1 ≠ paint e.2 := by
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (piece_scoped i) e used)
    have edge : e ∈ paddedComplete.2 := List.mem_flatMap.mpr ⟨i,by simp,used⟩
    exact fit _ (List.contains_iff_mem.mp both.1) _ (List.contains_iff_mem.mp both.2)
      (adjacent_iff.mpr (.inl edge))
  let a := privateStart i
  let u := (terminals i).1
  let v := (terminals i).2
  have requires (e : Edge)
      (listed : e ∈ [(u,a+1),(u,a+2),(a,a+1),(a,a+2),(a+1,a+2),(a,v)]) :
      paint e.1 ≠ paint e.2 := distinct e listed
  have same := same_of_diamond (requires (u,a+1) (by simp)) (requires (u,a+2) (by simp))
    (requires (a,a+1) (by simp)) (requires (a,a+2) (by simp)) (requires (a+1,a+2) (by simp))
  exact fun eq => requires (a,v) (by simp) (same.symm.trans eq)

theorem padded_unsatisfiable : ¬ Colourable paddedComplete 3 := by
  rintro ⟨paint,fit⟩
  exact four_distinct_impossible (padded_forces_edge fit 0) (padded_forces_edge fit 1)
    (padded_forces_edge fit 2) (padded_forces_edge fit 3) (padded_forces_edge fit 4) (padded_forces_edge fit 5)

theorem padded_row_count : (system paddedComplete).length = 6 := by decide +kernel

theorem padded_passes : rejects paddedComplete = false := by decide +kernel

end CanonicalResidual.ColourApexFold.SquareParity.Controls
