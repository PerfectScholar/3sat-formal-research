import ResidualColourPaletteBoundaryGateWitnessSparseEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope Table)
open WitnessSplit (Covered)

set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

private def guard : Row := [(0,true)]
private def choice (i : Nat) : Row := [(i,true),(6,true),(7,true)]
private def tail : CNF Nat := [choice 1,choice 2,choice 3,choice 4,choice 5]
private def rows : CNF Nat := guard :: tail

private def bad (p : Literal Nat) : Bool := decide (6 ≤ p.1)
private def directed (p q : Literal Nat) : Bool := bad p && !bad q
private def permits (p q : Literal Nat) : Bool := !(directed p q || directed q p)

private def alphabet : Row := WitnessBinary.alphabet rows
private def table : Table :=
  GuardImplicationTable.recordRows alphabet fun p => alphabet.filter (permits p)
private def source : Scope := (table,rows)
private def state : WitnessPath.State := (rows,WitnessPath.initial source)
private def fixed : WitnessPath.Edges := WitnessPath.close state
private def witness : Row := [(0,true),(1,true),(2,true),(3,true),(4,true),(5,true)]

theorem all_thirty_initial_links : (graph (source,WitnessPath.initial source)).2.length = 30 := by
  decide +kernel

private theorem raw_cover : Covered table rows := by
  refine ⟨witness,?_,by decide +kernel,?_⟩
  · intro p hp
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [rows,tail,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0,true),by decide,by decide⟩
    · exact ⟨(1,true),by decide,by decide⟩
    · exact ⟨(2,true),by decide,by decide⟩
    · exact ⟨(3,true),by decide,by decide⟩
    · exact ⟨(4,true),by decide,by decide⟩
    · exact ⟨(5,true),by decide,by decide⟩

private theorem allowed_table {p q : Literal Nat} (hp : p ∈ alphabet) :
    Support.allowedPair table p q = true ↔ q ∈ alphabet ∧ permits p q = true := by
  unfold Support.allowedPair table
  rw [GuardImplicationTable.read_records,ite_eq_left hp,List.contains_iff_mem,List.mem_filter]

private theorem diagonal_live {p : Literal Nat} (used : (p,p) ∈ fixed) :
    p ∈ alphabet ∧ bad p = false := by
  have inside : fixed ⊆ WitnessPath.initial source := (WitnessPath.close_sublist state).subset
  obtain ⟨first,_,_,_,_,_⟩ := WitnessPairLearning.edges_exact.mp (inside used)
  have ht : guard ∈ rows := List.mem_cons_self
  obtain ⟨q,hq,joint,_⟩ := WitnessPath.close_supported state (p,p) used guard ht
  have eq : q = (0,true) := List.mem_singleton.mp hq
  subst q
  have edge := (WitnessPairLearning.edges_exact.mp (inside joint)).2.2.2.2.1
  have accepted := (allowed_table first).mp edge
  exact ⟨first,Bool.eq_false_iff.mpr (by
    intro no
    have guardIsGood : bad (0,true) = false := rfl
    simp [permits,directed,no,guardIsGood] at accepted)⟩

private theorem real_alphabet {r : Row} (used : r ∈ (graph (source,fixed)).1) {p : Literal Nat} (picked : p ∈ r) :
    p ∈ alphabet ∧ bad p = false := by
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact diagonal_live (liveRow_exact.mp picked).2

theorem live_graph_loses_all_conflicts : (graph (source,fixed)).2 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e used badEdge
  obtain ⟨left,right,_⟩ := links_exact.mp used
  have good : (e.1.all fun p => e.2.all fun q => WitnessSeparator.compatibleWith ((table,p),q)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨pa,pg⟩ := real_alphabet left hp
    obtain ⟨qa,qg⟩ := real_alphabet right hq
    have safeP : permits p q = true := by simp [permits,directed,pg,qg]
    have safeQ : permits q p = true := by simp [permits,directed,qg,pg]
    exact Bool.and_eq_true_iff.mpr ⟨(allowed_table pa).mpr ⟨qa,safeP⟩,(allowed_table qa).mpr ⟨pa,safeQ⟩⟩
  change (!(e.1.all fun p => e.2.all fun q => WitnessSeparator.compatibleWith ((table,p),q))) = true at badEdge
  rw [good] at badEdge
  cases badEdge

private theorem edgeless_done (g : Graph) (empty : g.2 = []) : (sweep g).1 = [] := by
  let tick (s : Graph) := advance (links g.1,s)
  have bound (n : Nat) (s : Graph) (fuel : s.1.length ≤ n) (edgeless : s.2 = []) :
      (tick^[n] s).1 = [] := by
    induction n generalizing s with
    | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
    | succ n ih =>
      cases hrows : s.1 with
      | nil =>
        have eq : tick s = s := by simp [tick,advance,pick,hrows]
        simpa only [Function.iterate_fixed eq] using hrows
      | cons r rs =>
        have pickFirst : pick s = some r := by simp [pick,hrows,neighbors,adjacent,edgeless]
        have head : r ∈ s.1 := hrows.symm ▸ List.mem_cons_self
        have small : (tick s).1.length < s.1.length := by
          simp only [tick,advance,pickFirst,Option.elim_some,fill,remaining]
          exact List.length_filter_lt_length_iff_exists.mpr ⟨r,head,by simp⟩
        have emptyNext : (tick s).2 = [] := by simp [tick,advance,pickFirst,fill,keep,adjacent,edgeless]
        rw [Function.iterate_succ_apply]
        exact ih (tick s) (by omega) emptyNext
  exact bound g.1.length g le_rfl empty

private theorem solve_edgeless_model {s : Scope} (model : Covered s.1 s.2)
    (missing : (graph (s,WitnessPath.close (s.2,WitnessPath.initial s))).2 = []) :
    solve s = some true := by
  let es := WitnessPath.close (s.2,WitnessPath.initial s)
  have never : WitnessPath.killed (s.2,es) ≠ true := fun h => WitnessPath.killed_refutes (s := s) h model
  have done := edgeless_done (graph (s,es)) missing
  have empty : (sweep (graph (s,es))).1.isEmpty = true := List.isEmpty_iff.mpr done
  change (if WitnessPath.killed (s.2,es) then some false
    else if (sweep (graph (s,es))).1.isEmpty then some true else none) = some true
  rw [ite_eq_right never,ite_eq_left empty]

theorem sparse_entry_accepts_six_rows : solve source = some true :=
  solve_edgeless_model (s := source) raw_cover live_graph_loses_all_conflicts

private theorem basic_open_on_model {s : Scope} (wide : ¬ s.2.length ≤ 3) (seen : Covered s.1 s.2) :
    WitnessPath.basic s = none := by
  have live : WitnessPath.killed (s.2,WitnessPath.close (s.2,WitnessPath.initial s)) ≠ true :=
    fun h => WitnessPath.killed_refutes h seen
  unfold WitnessPath.basic WitnessPath.report
  rw [ite_eq_right live,ite_eq_right wide]

theorem first_pivot_leaves_the_same_example_open : WitnessPath.solve source = none := by
  have sides : WitnessSeparator.sides (source,guard) = [tail] := by decide +kernel
  have only : WitnessPath.choices ((table,guard),[tail]) = [(0,true)] := by decide +kernel
  have root : guard ∈ source.2 := List.mem_cons_self
  obtain ⟨p,used,_,each⟩ := (WitnessSeparator.separator_exact root).mp raw_cover
  have pEq : p = (0,true) := List.mem_singleton.mp used
  subst p
  have one : tail ∈ WitnessSeparator.sides (source,guard) := sides.symm ▸ List.mem_cons_self
  have stillWide : ¬ ((WitnessSeparator.pinned ((table,(0,true)),tail)).length ≤ 3) := by decide
  have later := basic_open_on_model (s := (table,WitnessSeparator.pinned ((table,(0,true)),tail)))
    stillWide (each tail one)
  have onFrame : WitnessPath.answer ((table,guard),[tail]) = none := by
    unfold WitnessPath.answer
    rw [only]
    simp only [List.map_cons,List.map_nil,WitnessPath.phase,later,WitnessSeparator.meetAnswers,
      WitnessSeparator.joinAnswers]
    rfl
  have onCut : WitnessPath.test (source,guard) = none := by
    unfold WitnessPath.test
    rw [sides]
    exact onFrame
  have first : source.2.find? (fun _ => true) = some guard := rfl
  have initial : WitnessPath.basic source = none := basic_open_on_model (by decide) raw_cover
  simp only [WitnessPath.solve,initial,Option.orElse_none,WitnessPath.pivot,first,Option.elim_some,onCut]

private def smallRows : CNF Nat := [[(0,true)],[(1,true)],[(2,true)],[(3,true)]]
private def dense : Graph := (smallRows,links smallRows)
private def nearlyDense : Graph := (smallRows,(links smallRows).filter fun p =>
  !(((p.1 == [(0,true)]) && (p.2 == [(1,true)])) || ((p.1 == [(1,true)]) && (p.2 == [(0,true)]))))

theorem one_link_changes_recognition :
    (sweep nearlyDense).1 = [] ∧ (sweep dense).1 = smallRows := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse
