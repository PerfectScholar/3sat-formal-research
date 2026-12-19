import ResidualColourPairRigidAffineProjection

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)

def aggregate (xs : List (Option Equations)) : Option Equations :=
  if xs.all Option.isSome then some ((xs.map (fun a => a.getD [])).flatten) else none

def summaries (c : Context) : List (Option Equations) := (board c.1).map fun ns => summarize (c,ns)

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (aggregate (summaries c)).map XORSAT.solve

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

theorem aggregate_present {xs : List (Option Equations)} {H : Equations} (hit : aggregate xs = some H)
    {v : Option Equations} (used : v ∈ xs) : ∃ F,v = some F := by
  unfold aggregate at hit
  split at hit
  · rename_i allLive
    cases v with
    | none => have invalid := List.all_eq_true.mp allLive _ used; contradiction
    | some F => exact ⟨F,rfl⟩
  · contradiction

theorem aggregate_exact {xs : List (Option Equations)} {H : Equations} (hit : aggregate xs = some H)
    (a : Nat → Bool) :
    H.Holds a ↔ ∀ v ∈ xs, ∃ F, v = some F ∧ F.Holds a := by
  unfold aggregate at hit
  split at hit
  · rename_i allLive
    obtain rfl := Option.some.inj hit
    constructor
    · intro fit v used
      cases v with
      | none =>
        have no := List.all_eq_true.mp allLive _ used
        contradiction
      | some F =>
        refine ⟨F,rfl,fun e seen => fit e ?_⟩
        exact List.mem_flatten.mpr ⟨F,List.mem_map_of_mem (f := fun x => x.getD []) used,seen⟩
    · intro fit e seen
      obtain ⟨F,used,inF⟩ := List.mem_flatten.mp seen
      obtain ⟨v,listed,rfl⟩ := List.mem_map.mp used
      obtain ⟨G,rfl,good⟩ := fit v listed
      exact good e inF
  · contradiction

theorem aggregate_total {xs : List (Option Equations)}
    (live : ∀ v ∈ xs, ∃ F, v = some F) : ∃ H, aggregate xs = some H := by
  have all : xs.all Option.isSome = true := List.all_eq_true.mpr fun v used => by
    obtain ⟨_,rfl⟩ := live v used
    rfl
  exact ⟨_,ite_eq_left all⟩

theorem assembled_exact {p : Pattern} {H : Equations}
    (hit : aggregate (summaries (prepare p,rigid (prepare p))) = some H) (a : Nat → Bool) :
    H.Holds a ↔ ∀ ns ∈ board (prepare p), ScopedAt p ns a := by
  have exactRows := aggregate_exact hit a
  refine exactRows.trans ⟨?_,?_⟩
  · intro h ns used
    obtain ⟨F,found,fit⟩ := h _ (List.mem_map_of_mem (f := fun ns => summarize ((prepare p,rigid (prepare p)),ns)) used)
    exact (summarize_exact found a).mp fit
  · intro h v used
    obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨F,found⟩ := aggregate_present hit (List.mem_map_of_mem (f := fun ns =>
      summarize ((prepare p,rigid (prepare p)),ns)) listed)
    exact ⟨F,found,(summarize_exact found a).mpr (h ns listed)⟩

theorem solve_prepared_exact {p : Pattern} {b : Bool} (got : solvePrepared (prepare p) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  unfold solvePrepared solveWith at got
  split at got
  · rename_i bad
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (fun ⟨z,_,fit,_⟩ => (conflict_exact (frame_width p)).mp bad ⟨z,fit⟩)
  · rename_i calm
    have sat : (frame p).Satisfiable := by
      by_contra no
      exact calm ((conflict_exact (frame_width p)).mpr no)
    cases collected : aggregate (summaries (prepare p,rigid (prepare p))) with
    | none => simp only [collected,Option.map_none,reduceCtorEq] at got
    | some H =>
      have equal : XORSAT.solve H = b := by simpa only [collected,Option.map_some,Option.some.injEq] using got
      subst b
      rw [XORSAT.solve_eq_true_iff]
      exact (exists_congr (assembled_exact collected)).trans
        ((and_iff_right sat).symm.trans (coherent_board_exact p))

theorem solve_prepared_total {p : Pattern}
    (live : ∀ ns ∈ board (prepare p), ∃ H, summarize ((prepare p,rigid (prepare p)),ns) = some H) :
    ∃ b, solvePrepared (prepare p) = some b := by
  have ready : ∃ H, aggregate (summaries (prepare p,rigid (prepare p))) = some H := by
    apply aggregate_total
    intro v used
    obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp used
    exact live ns listed
  unfold solvePrepared solveWith
  split
  · exact ⟨false,rfl⟩
  · obtain ⟨H,eq⟩ := ready
    exact ⟨XORSAT.solve H,by rw [eq,Option.map_some]⟩

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,step⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live step

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
