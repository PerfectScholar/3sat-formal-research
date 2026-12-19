import ResidualColourPairForcedComponents

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)

abbrev Scope := Prepared × List Nat

def region (q : Scope) : Region := (q.1.1,q.2)

def possible (o : Oracle) (x : Nat) (b : Bool) : Bool :=
  !precedes o (x,b) (x,!b)

def test (q : Scope) (x : Nat) (b : Bool) : Bool :=
  let a := candidate q.1.2 x b
  possible q.1.2 x b && TwoSAT.solve (LearnedSign.SharedParity.parityCNF q.1.1 (localOff q.2 a))

def testBoth (q : Scope) (x : Nat) : Bool := test q x false || test q x true

def solvePart (q : Scope) : Option Bool := (pick (region q) q.1.2).map (testBoth q)

def solveBoard (s : Prepared) (board : List (List Nat)) : Option Bool :=
  CutFactor.report (board.map fun ns => solvePart (s,ns))

def solvePrepared (s : Prepared) : Option Bool :=
  if s.2.1 then some false else solveBoard s (pieces s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

theorem possible_exact {p : Pattern} {x : Nat} {b : Bool} :
    possible (build (frame p)) x b = true ↔
      ∃ z : Nat → Bool,(frame p).eval z = true ∧ z x = b := by
  classical
  unfold possible
  rw [Bool.not_eq_true']
  constructor
  · intro noImp
    by_contra noneLive
    have imp := (precedes_value (frame_width p) (u := (x,b)) (v := (x,!b))).mpr
      (fun z fit pin => (noneLive ⟨z,fit,pin⟩).elim)
    exact Bool.false_ne_true (noImp.symm.trans imp)
  · rintro ⟨z,fit,pin⟩
    apply Bool.eq_false_iff.mpr
    intro imp
    have impossible := pin.symm.trans ((precedes_value (frame_width p)).mp imp z fit pin)
    cases b <;> contradiction

theorem test_exact {p : Pattern} {ns : List Nat} {x : Nat}
    (split : splits (p,ns) (build (frame p)) x = true) (b : Bool) :
    test (prepare p,ns) x b = true ↔ ∃ z d,ProjectedModel (p,ns) z d ∧ z x = b := by
  let a := candidate (build (frame p)) x b
  have sameOff {z : Nat → Bool} (fit : (frame p).eval z = true) (pin : z x = b) :
      localOff ns a = localOff ns z := by
    apply List.filter_congr
    intro v live
    exact congrArg Bool.not (by
      simpa only [a,← pin] using projected_candidate_agrees (frame_width p) split fit live)
  change (possible (build (frame p)) x b && TwoSAT.solve
    (LearnedSign.SharedParity.parityCNF p (localOff ns a))) = true ↔ _
  rw [Bool.and_eq_true_iff,possible_exact,sat_parity (p,ns) a]
  constructor
  · rintro ⟨⟨z,fit,pin⟩,d,signs⟩
    exact ⟨z,d,⟨fit,sameOff fit pin ▸ signs⟩,pin⟩
  · rintro ⟨z,d,⟨fit,signs⟩,pin⟩
    exact ⟨⟨z,fit,pin⟩,d,by rwa [sameOff fit pin]⟩

theorem test_both_exact {p : Pattern} {ns : List Nat} {x : Nat}
    (split : splits (p,ns) (build (frame p)) x = true) :
    testBoth (prepare p,ns) x = true ↔ ProjectedFeasible (p,ns) := by
  rw [testBoth,Bool.or_eq_true_iff,test_exact split false,test_exact split true]
  constructor
  · rintro (⟨z,d,fit,_⟩ | ⟨z,d,fit,_⟩) <;> exact ⟨z,d,fit⟩
  · rintro ⟨z,d,fit⟩
    cases h : z x
    · exact .inl ⟨z,d,fit,h⟩
    · exact .inr ⟨z,d,fit,h⟩

theorem solve_part_exact {p : Pattern} {ns : List Nat} {b : Bool} (got : solvePart (prepare p,ns) = some b) :
    b = true ↔ ProjectedFeasible (p,ns) := by
  change (pick (p,ns) (build (frame p))).map (testBoth (prepare p,ns)) = some b at got
  cases h : pick (p,ns) (build (frame p)) with
  | none => simp [h] at got
  | some x =>
    have same : testBoth (prepare p,ns) x = b := by simpa only [h,Option.map_some,Option.some.injEq] using got
    exact same ▸ test_both_exact (List.find?_some h)

theorem solve_part_total {p : Pattern} {ns : List Nat} (bound : AtMostTwoProjections (frame p) ns) :
    ∃ b,solvePart (prepare p,ns) = some b := by
  change ∃ b,(pick (p,ns) (build (frame p))).map (testBoth (prepare p,ns)) = some b
  obtain ⟨v,used,yes⟩ := pivot_of_two_projections (q := (p,ns)) (frame_width p) bound
  cases h : pick (p,ns) (build (frame p)) with
  | none => exact ((List.find?_eq_none.mp h v used) yes).elim
  | some x => exact ⟨testBoth (prepare p,ns) x,rfl⟩

theorem solve_board_exact {p : Pattern} {board : List (List Nat)} {b : Bool}
    (got : solveBoard (prepare p) board = some b) :
    b = true ↔ ∀ ns ∈ board, ProjectedFeasible (p,ns) := by
  cases b
  · obtain ⟨ns,used,bad⟩ := List.mem_map.mp (CutFactor.report_false got)
    exact iff_of_false (by decide) (fun all => Bool.false_ne_true ((solve_part_exact bad).mpr (all ns used)))
  · have all := CutFactor.report_true got
    exact ⟨fun _ ns used => (solve_part_exact (all _ (List.mem_map_of_mem used))).mp rfl,fun _ => rfl⟩

theorem solve_prepared_exact {p : Pattern} {b : Bool} (got : solvePrepared (prepare p) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  rw [← pieces_exact]
  change (if (build (frame p)).1 then some false else
    CutFactor.report ((pieces (prepare p)).map fun ns => solvePart (prepare p,ns))) = some b at got
  split at got
  · rename_i conflict
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (fun h => (GuardImplicationTable.conflict_exact (frame_width p)).mp conflict h.1)
  · rename_i safe
    have sat : (frame p).Satisfiable := by
      by_contra no
      exact safe ((GuardImplicationTable.conflict_exact (frame_width p)).mpr no)
    exact (solve_board_exact got).trans (and_iff_right sat).symm

theorem solve_board_total {p : Pattern} {board : List (List Nat)}
    (bound : ∀ ns ∈ board, AtMostTwoProjections (frame p) ns) :
    ∃ b,solveBoard (prepare p) board = some b := by
  let answers := board.map fun ns => solvePart (prepare p,ns)
  change ∃ b,CutFactor.report answers = some b
  by_cases bad : answers.contains (some false) = true
  · exact ⟨false,by rw [CutFactor.report,ite_eq_left bad]⟩
  · have all : answers.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro a used
      obtain ⟨ns,live,rfl⟩ := List.mem_map.mp used
      obtain ⟨b,hit⟩ := solve_part_total (bound ns live)
      cases b
      · exact (bad (List.contains_iff_mem.mpr (hit ▸ used))).elim
      · simp [hit]
    exact ⟨true,CutFactor.report_all_true (fun r used => beq_iff_eq.mp (List.all_eq_true.mp all r used))⟩

theorem solve_prepared_total {p : Pattern}
    (bound : ∀ ns ∈ pieces (prepare p), AtMostTwoProjections (frame p) ns) :
    ∃ b,solvePrepared (prepare p) = some b := by
  unfold solvePrepared
  split
  · exact ⟨false,rfl⟩
  · exact solve_board_total bound

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_total {g : Graph} {x : Nat} (good : shape (inspect (g,x)) = true)
    (bound : ∀ ns ∈ pieces (prepare (inspect (g,x))), AtMostTwoProjections (frame (inspect (g,x))) ns) :
    ∃ b,attempt (g,x) = some b := by
  simpa [attempt,good] using solve_prepared_total bound

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,step⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live step

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced
