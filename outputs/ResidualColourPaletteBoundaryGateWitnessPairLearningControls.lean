import ResidualColourPaletteBoundaryGateWitnessPairLearningEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PhaseSubclause (removeLiteral)
open Support (Scope Table)
open WitnessPairSeparator (Labels)

set_option maxRecDepth 7500
set_option maxHeartbeats 2150000

private def row1 : Clause Nat := [(0,true),(1,true),(2,true)]
private def row2 : Clause Nat := [(3,true),(4,true),(5,true)]
private def row3 : Clause Nat := [(1,true),(2,true),(6,true)]
private def rows : CNF Nat := [row1,row2,row3]

private def bad (repair : Bool) (p q : Nat) : Bool :=
  ((p == 1 || p == 2) && (q == 3 || q == 4 || q == 5)) ||
    (p == 0 && (q == 1 || q == 2 || q == 3 || q == 4 || (!repair && q == 6)))

private def table (repair : Bool) : Table :=
  let ls := WitnessBinary.alphabet rows
  GuardImplicationTable.recordRows ls fun p =>
    ls.filter fun q => !(bad repair p.1 q.1 || bad repair q.1 p.1)

private def exampleScope (repair : Bool) : Scope := (table repair,rows)

private def cross : Labels :=
  let ls := WitnessBinary.alphabet [row1,row2]
  let board := GuardImplicationTable.recordRows ls fun p =>
    ls.filter fun q => !(((p.1 == 1 || p.1 == 2) && (q.1 == 4 || q.1 == 5)) ||
      ((q.1 == 1 || q.1 == 2) && (p.1 == 4 || p.1 == 5)))
  (board,(row1,row2))

theorem genuine_binary_consequence :
    [(0,true),(3,true)] ∈ pairCuts cross ∧ ¬ Joint cross [(0,true)] ∧ ¬ Joint cross [(3,true)] := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro one
    have witness : ((1,true),(3,true)) ∈ edges cross := by decide +kernel
    have claimed := (joint_iff _ _).mp one _ witness
    simp at claimed
  · intro one
    have witness : ((0,true),(4,true)) ∈ edges cross := by decide +kernel
    have claimed := (joint_iff _ _).mp one _ witness
    simp at claimed

theorem both_rows_allow_choices_but_force_units :
    (edges (table false,(row1,row2))).length = 1 ∧
    0 < (edges (table false,(row1,row3))).length ∧
    0 < (edges (table false,(row2,row3))).length ∧
    [WitnessBinary.offer (0,true)] ∈ learned (exampleScope false) ∧
    [WitnessBinary.offer (6,true)] ∈ learned (exampleScope false) := by
  decide +kernel

theorem pair_learning_breaks_the_old_fixed_point :
    WitnessClosure.step (WitnessBinary.formula (exampleScope false)) = WitnessBinary.formula (exampleScope false) ∧
    WitnessClosure.decideLocal (exampleScope false) = none ∧
    decideLocal (exampleScope false) = some false := by
  let s := exampleScope false
  let f := WitnessBinary.formula s
  have fixed : WitnessClosure.step f = f := by decide +kernel
  have wide : WitnessBinary.fits s.2 = false := by decide +kernel
  have oldVerdict : WitnessClosure.verdict f = none := by decide +kernel
  have noWitness : WitnessBinary.decideLocal s = none := by decide +kernel
  have closeOld : WitnessClosure.close f = f := Function.iterate_fixed fixed _
  have old : WitnessClosure.decideLocal s = none := by
    unfold WitnessClosure.decideLocal WitnessClosure.decideFormula
    simp only [wide,Bool.false_eq_true,ite_false]
    change (WitnessClosure.verdict (WitnessClosure.close f)).orElse (fun _ => WitnessBinary.decideLocal s) = none
    simp only [closeOld,oldVerdict,noWitness,Option.orElse_none]
  exact ⟨fixed,old,by decide +kernel⟩

private def repaired : CNF Nat := strengthen (exampleScope true)

private def repairedValue (n : Nat) : Bool :=
  n == WitnessBinary.name (0,true) || n == WitnessBinary.name (5,true) ||
    n == WitnessBinary.name (6,true)

private theorem verdict_under_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    WitnessClosure.verdict f = if WitnessBinary.fits f then some true else none := by
  have known : (WitnessClosure.binary f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)
  have good : ¬ (GuardImplicationTable.build (WitnessClosure.binary f)).1 = true :=
    fun h => (GuardImplicationTable.conflict_exact (WitnessClosure.binary_width f)).mp h ⟨a,known⟩
  simp only [WitnessClosure.verdict,ite_eq_right good]

private theorem banned_by_forced {f : CNF Nat} {p q : Literal Nat}
    (forced : [WitnessBinary.offer p] ∈ WitnessClosure.binary f)
    (banned : WitnessBinary.forbid (p,q) ∈ WitnessClosure.binary f)
    {a : Nat → Bool} (model : (WitnessClosure.binary f).eval a = true) :
    a (WitnessBinary.name q) = false := by
  have yes := (CNF.eval_eq_true_iff ..).mp model _ forced
  have no := (CNF.eval_eq_true_iff ..).mp model _ banned
  rw [Clause.eval_eq_true_iff] at yes no
  simp only [List.mem_singleton] at yes
  obtain ⟨p',rfl,on⟩ := yes
  change a (WitnessBinary.name p) = true at on
  simpa [WitnessBinary.forbid,on] using no

private theorem trim_three {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (width : r.length = 3) (member : l ∈ r)
    (off : ∀ a, (WitnessClosure.binary f).eval a = true → a l.1 ≠ l.2) :
    (WitnessClosure.trim (GuardImplicationTable.build (WitnessClosure.binary f),r)).length ≤ 2 := by
  let o := GuardImplicationTable.build (WitnessClosure.binary f)
  have droppable : WitnessClosure.droppable (o,r) l = true :=
    (WitnessClosure.droppable_exact f r l).mpr (fun a model on => (off a model on).elim)
  have wide : ¬ WitnessClosure.short r = true := by simp [WitnessClosure.short,width]
  unfold WitnessClosure.trim
  rw [ite_eq_right wide]
  change ((r.find? (WitnessClosure.droppable (o,r))).elim r (removeLiteral r)).length ≤ 2
  cases h : r.find? (WitnessClosure.droppable (o,r)) with
  | none => exact (List.find?_eq_none.mp h l member droppable).elim
  | some p =>
    change (removeLiteral r p).length ≤ 2
    have shortened : (removeLiteral r p).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨p,List.mem_of_find?_eq_some h,by simp⟩
    omega

private theorem repaired_step_is_binary : WitnessBinary.fits (WitnessClosure.step repaired) = true := by
  let o := GuardImplicationTable.build (WitnessClosure.binary repaired)
  have unit : [WitnessBinary.offer (0,true)] ∈ WitnessClosure.binary repaired := by decide +kernel
  have banX : WitnessBinary.forbid ((0,true),(1,true)) ∈ WitnessClosure.binary repaired := by decide +kernel
  have banU : WitnessBinary.forbid ((0,true),(3,true)) ∈ WitnessClosure.binary repaired := by decide +kernel
  have offX (a : Nat → Bool) (model : (WitnessClosure.binary repaired).eval a = true) :
      a (WitnessBinary.offer (1,true)).1 ≠ (WitnessBinary.offer (1,true)).2 :=
    Bool.eq_false_iff.mp (banned_by_forced unit banX model)
  have offU (a : Nat → Bool) (model : (WitnessClosure.binary repaired).eval a = true) :
      a (WitnessBinary.offer (3,true)).1 ≠ (WitnessBinary.offer (3,true)).2 :=
    Bool.eq_false_iff.mp (banned_by_forced unit banU model)
  apply List.all_eq_true.mpr
  intro c hc
  apply decide_eq_true
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  change (WitnessClosure.trim (o,r)).length ≤ 2
  rcases List.mem_append.mp hr with orig | learnedRow
  · rcases List.mem_append.mp orig with offerRow | deniedRow
    · obtain ⟨row,listed,rfl⟩ := List.mem_map.mp offerRow
      change row ∈ [row1,row2,row3] at listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl
      · exact trim_three (f := repaired) (l := WitnessBinary.offer (1,true)) rfl
          (List.mem_cons_of_mem _ List.mem_cons_self) offX
      · exact trim_three (f := repaired) (l := WitnessBinary.offer (3,true)) rfl List.mem_cons_self offU
      · exact trim_three (f := repaired) (l := WitnessBinary.offer (1,true)) rfl List.mem_cons_self offX
    · obtain ⟨p,_,part⟩ := List.mem_flatMap.mp deniedRow
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp part
      exact (WitnessClosure.trim_sublist _).length_le.trans (Nat.le_refl 2)
  · exact (WitnessClosure.trim_sublist _).length_le.trans (learned_width learnedRow)

private theorem repaired_facts : (learned (exampleScope true)).isEmpty = false := by decide +kernel

private theorem repaired_model : repaired.eval repairedValue = true := by decide +kernel

private theorem repaired_wide : WitnessBinary.fits repaired = false := by decide +kernel

private theorem repaired_fuel : 1 ≤ WitnessClosure.bits repaired := by decide +kernel

private theorem repaired_first : WitnessClosure.verdict repaired = none :=
  (verdict_under_model repaired_model).trans (ite_eq_right (Bool.eq_false_iff.mp repaired_wide))

private theorem repaired_stable : WitnessClosure.step (WitnessClosure.step repaired) = WitnessClosure.step repaired := by
  apply (WitnessClosure.step_fixed_iff _).mpr
  intro c hc fail
  exact Bool.noConfusion ((List.all_eq_true.mp repaired_step_is_binary c hc).symm.trans fail)

private theorem repaired_closed : WitnessClosure.close repaired = WitnessClosure.step repaired := by
  have fixed : WitnessClosure.step (WitnessClosure.step^[1] repaired) = WitnessClosure.step^[1] repaired := by
    simpa only [Function.iterate_one] using repaired_stable
  simpa only [Function.iterate_one] using WitnessClosure.close_of_iterate repaired_fuel fixed

private theorem repaired_last : WitnessClosure.verdict (WitnessClosure.step repaired) = some true := by
  have model : (WitnessClosure.step repaired).eval repairedValue = true :=
    (WitnessClosure.step_eval repaired repairedValue).trans repaired_model
  exact (verdict_under_model model).trans (ite_eq_left repaired_step_is_binary)

private theorem repaired_solve : solveFormula repaired = some true := by
  unfold solveFormula WitnessClosure.decideFormula
  rw [repaired_first,Option.orElse_none,repaired_closed]
  exact repaired_last

theorem matched_repair_decides_satisfiable : decideLocal (exampleScope true) = some true := by
  unfold decideLocal solveLearned
  rw [ite_eq_right (Bool.eq_false_iff.mp repaired_facts)]
  exact repaired_solve

private def colourRow (i : Nat) : Clause Nat :=
  [(3*i,true),(3*i+1,true),(3*i+2,true)]

private def fourRows : CNF Nat := [colourRow 0,colourRow 1,colourRow 2,colourRow 3]

private def colourAlphabet : Clause Nat := WitnessBinary.alphabet fourRows

private def colourTable : Table :=
  GuardImplicationTable.recordRows colourAlphabet fun p =>
    colourAlphabet.filter fun q => (p.1 / 3 == q.1 / 3) || (p.1 % 3 != q.1 % 3)

private def fourScope : Scope := (colourTable,fourRows)

theorem four_way_learns_nothing :
    (fourRows.all fun p => fourRows.all fun q => !(edges (colourTable,(p,q))).isEmpty) = true ∧
    learned fourScope = [] ∧ decideLocal fourScope = none := by
  decide +kernel

private theorem group_of {i : Nat} {p : Literal Nat} (used : p ∈ colourRow i) : p.1 / 3 = i := by
  simp only [colourRow,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> omega

private def colour (p : Literal Nat) : Fin 3 := ⟨p.1 % 3,Nat.mod_lt _ (by decide)⟩

private theorem colours_differ {i j : Nat} {p q : Literal Nat} (different : i ≠ j)
    (hp : p ∈ colourRow i) (hq : q ∈ colourRow j) (active : p ∈ colourAlphabet)
    (ok : Support.allowedPair colourTable p q = true) : colour p ≠ colour q := by
  have members : p.1 / 3 ≠ q.1 / 3 := fun h => different ((group_of hp).symm.trans (h.trans (group_of hq)))
  unfold Support.allowedPair colourTable at ok
  rw [GuardImplicationTable.read_records,ite_eq_left active,List.contains_iff_mem] at ok
  have branch := Bool.or_eq_true_iff.mp (List.mem_filter.mp ok).2
  have noSame := branch.resolve_left (fun h => members (beq_iff_eq.mp h))
  exact fun h => (bne_iff_ne.mp noSame) (congrArg Fin.val h)

private theorem no_four_colours :
    ∀ a b c d : Fin 3,¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  decide +kernel

theorem four_way_has_no_joint_cover : ¬ WitnessSplit.Covered colourTable fourRows := by
  rintro ⟨ps,_,compatible,coversAll⟩
  have row0 : colourRow 0 ∈ fourRows := by decide
  have row1 : colourRow 1 ∈ fourRows := by decide
  have row2 : colourRow 2 ∈ fourRows := by decide
  have row3 : colourRow 3 ∈ fourRows := by decide
  obtain ⟨p,hp,hps⟩ := coversAll _ row0
  obtain ⟨q,hq,hqs⟩ := coversAll _ row1
  obtain ⟨r,hr,hrs⟩ := coversAll _ row2
  obtain ⟨s,hs,hss⟩ := coversAll _ row3
  have active {c : Clause Nat} {u : Literal Nat} (row : c ∈ fourRows) (used : u ∈ c) :
      u ∈ colourAlphabet := WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨c,row,used⟩)
  have ok := (Witness.clique_exact _).mp compatible
  exact no_four_colours (colour p) (colour q) (colour r) (colour s)
    ⟨colours_differ (by decide) hp hq (active row0 hp) (ok p hps q hqs),
     colours_differ (by decide) hp hr (active row0 hp) (ok p hps r hrs),
     colours_differ (by decide) hp hs (active row0 hp) (ok p hps s hss),
     colours_differ (by decide) hq hr (active row1 hq) (ok q hqs r hrs),
     colours_differ (by decide) hq hs (active row1 hq) (ok q hqs s hss),
     colours_differ (by decide) hr hs (active row2 hr) (ok r hrs s hss)⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning
