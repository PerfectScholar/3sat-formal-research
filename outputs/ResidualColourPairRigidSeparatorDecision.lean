import ResidualColourPairRigidSeparator

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid

open Cslib.Logic.PL
open Erase (Pattern inspect)

def solveCut (q : Cut) : Option Bool := solveBoard q.1 (scopes q)

def search (s : Prepared) : Option Bool := (cuts s).findSome? fun cut => solveCut (s,cut)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then search (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

theorem fixed_adds_no_choices {p : Pattern} {cut region : List Nat} (fixed : Fixed p cut)
    (bound : AtMostTwoProjections (frame p) region) : AtMostTwoProjections (frame p) (cut ++ region) := by
  obtain ⟨a,b,models⟩ := bound
  classical
  let extend (z : Nat → Bool) (v : Nat) := if v ∈ cut then false else z v
  have onRegion {z a : Nat → Bool} (fit : (frame p).eval z = true)
      (agrees : ∀ v ∈ region,z v = a v) (v : Nat) (live : v ∈ cut ++ region) : z v = extend a v := by
    by_cases h : v ∈ cut
    · simpa only [extend,ite_eq_left h] using fixed v h z fit
    · simpa only [extend,ite_eq_right h] using agrees v ((List.mem_append.mp live).resolve_left h)
  exact ⟨extend a,extend b,fun z fit => (models z fit).imp (onRegion fit) (onRegion fit)⟩

theorem solve_cut_exact {p : Pattern} {cut : List Nat} {b : Bool}
    (valid : cut ∈ cuts (prepare p)) (found : solveCut (prepare p,cut) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d :=
  (solve_board_exact found).trans (scopes_exact (cut_fixed valid) (cut_connected valid))

theorem solve_cut_total {p : Pattern} {cut : List Nat}
    (bounded : ∀ ns ∈ scopes (prepare p,cut), AtMostTwoProjections (frame p) ns) :
    ∃ b,solveCut (prepare p,cut) = some b :=
  solve_board_total bounded

theorem search_exact {p : Pattern} {b : Bool} (found : search (prepare p) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  obtain ⟨_,valid,result⟩ := List.exists_of_findSome?_eq_some found
  exact solve_cut_exact valid result

theorem search_total {p : Pattern} {cut : List Nat} (valid : cut ∈ cuts (prepare p))
    (bounded : ∀ ns ∈ scopes (prepare p,cut), AtMostTwoProjections (frame p) ns) :
    ∃ b, search (prepare p) = some b := by
  cases result : search (prepare p) with
  | some b => exact ⟨b,rfl⟩
  | none =>
    obtain ⟨b,done⟩ := solve_cut_total bounded
    have missing := List.findSome?_eq_none_iff.mp result cut valid
    have impossible : (some b : Option Bool) = none := done.symm.trans missing
    nomatch impossible

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (found : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then search (prepare (inspect (g,x))) else none) = some b at found
  split at found
  · rename_i good
    exact (search_exact found).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_total {g : Graph} {x : Nat} {cut : List Nat} (good : shape (inspect (g,x)) = true)
    (valid : cut ∈ cuts (prepare (inspect (g,x))))
    (bounded : ∀ ns ∈ scopes (prepare (inspect (g,x)),cut),
      AtMostTwoProjections (frame (inspect (g,x))) ns) :
    ∃ b,attempt (g,x) = some b := by
  obtain ⟨b,found⟩ := search_total valid bounded
  exact ⟨b,by simpa only [attempt,ite_eq_left good] using found⟩

theorem answer_graph_exact {g : Graph} {b : Bool} (found : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,result⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_exact live result

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid
