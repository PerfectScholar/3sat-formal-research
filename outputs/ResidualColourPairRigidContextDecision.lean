import ResidualColourPairRigidContextClosure

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)

def alternatives (q : Packet) : Option Choices :=
  (pick (q.1.1.1,q.2) q.1.1.2).map (fun x => (phase q x false,phase q x true))

def collect (xs : List (Option Choices)) : Option ChoicesList :=
  if xs.all Option.isSome then some (xs.map (fun v => v.getD ([],[]))) else none

def program (c : Context) : Option ChoicesList :=
  collect ((board c.1).map (fun ns => alternatives (c,ns)))

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

theorem alternatives_exact {p : Pattern} {ns : List Nat} {q : Choices}
    (hit : alternatives ((prepare p,rigid (prepare p)),ns) = some q) (a : Nat → Bool) :
    HoldsEither q a ↔ ScopedAt p ns a := by
  let packet : Packet := ((prepare p,rigid (prepare p)),ns)
  change (pick (p,ns) (build (frame p))).map (fun x => (phase packet x false,phase packet x true)) = some q at hit
  cases which : pick (p,ns) (build (frame p)) with
  | none => simp only [which,Option.map_none,reduceCtorEq] at hit
  | some x =>
    have pairs : (phase packet x false,phase packet x true) = q := by
      simpa only [which,Option.map_some,Option.some.injEq] using hit
    subst q
    have split : splits (p,ns) (build (frame p)) x = true := List.find?_some which
    change (phase ((prepare p,rigid (prepare p)),ns) x false).Holds a ∨
        (phase ((prepare p,rigid (prepare p)),ns) x true).Holds a ↔ _
    rw [phase_exact split false,phase_exact split true]
    constructor
    · rintro (⟨z,t,fit,_,pins⟩ | ⟨z,t,fit,_,pins⟩) <;> exact ⟨z,t,fit,pins⟩
    · rintro ⟨z,t,fit,pins⟩
      cases value : z x
      · exact .inl ⟨z,t,fit,value,pins⟩
      · exact .inr ⟨z,t,fit,value,pins⟩

theorem alternatives_total {p : Pattern} {ns : List Nat} (bound : AtMostTwoProjections (frame p) ns) :
    ∃ q,alternatives ((prepare p,rigid (prepare p)),ns) = some q := by
  obtain ⟨x,inList,split⟩ := pivot_of_two_projections (q := (p,ns)) (frame_width p) bound
  change ∃ q,(pick (p,ns) (build (frame p))).map
    (fun x => (phase ((prepare p,rigid (prepare p)),ns) x false,phase ((prepare p,rigid (prepare p)),ns) x true)) =
    some q
  cases h : pick (p,ns) (build (frame p)) with
  | none => exact ((List.find?_eq_none.mp h x inList) split).elim
  | some y => exact ⟨_,rfl⟩

private theorem collect_all {xs : List (Option Choices)} {qs : ChoicesList} (found : collect xs = some qs) :
    xs.all Option.isSome = true := by
  unfold collect at found
  split at found
  · assumption
  · contradiction

private theorem has_choice {xs : List (Option Choices)} (live : xs.all Option.isSome = true)
    {o : Option Choices} (used : o ∈ xs) : ∃ q,o = some q := by
  cases o with
  | none =>
    have notSome := List.all_eq_true.mp live _ used
    contradiction
  | some q => exact ⟨q,rfl⟩

theorem collect_exact {xs : List (Option Choices)} {qs : ChoicesList} (found : collect xs = some qs)
    (a : Nat → Bool) :
    Models qs a ↔ ∀ o ∈ xs, ∃ q,o = some q ∧ HoldsEither q a := by
  have live := collect_all found
  have rows : xs.map (fun v => v.getD ([],[])) = qs := by simpa only [collect,live,ite_true,Option.some.injEq] using found
  subst qs
  constructor
  · intro all o used
    obtain ⟨q,rfl⟩ := has_choice live used
    exact ⟨q,rfl,all q (List.mem_map_of_mem (f := fun v => v.getD ([],[])) used)⟩
  · intro all q used
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp used
    obtain ⟨q,rfl,w⟩ := all v h
    exact w

theorem program_exact {p : Pattern} {qs : ChoicesList}
    (found : program (prepare p,rigid (prepare p)) = some qs) (a : Nat → Bool) :
    Models qs a ↔ ∀ ns ∈ board (prepare p), ScopedAt p ns a := by
  let c : Context := (prepare p,rigid (prepare p))
  let xs := (board (prepare p)).map fun ns => alternatives (c,ns)
  change collect xs = some qs at found
  refine (collect_exact found a).trans ⟨?_,?_⟩
  · intro all ns used
    obtain ⟨q,summarized,fit⟩ := all _ (List.mem_map_of_mem (f := fun ns => alternatives (c,ns)) used)
    exact (alternatives_exact summarized a).mp fit
  · intro all o used
    obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨q,eq⟩ := has_choice (collect_all found)
      (List.mem_map_of_mem (f := fun ns => alternatives (c,ns)) listed)
    exact ⟨q,eq,(alternatives_exact eq a).mpr (all ns listed)⟩

theorem program_total {p : Pattern} (bound : ∀ ns ∈ board (prepare p), AtMostTwoProjections (frame p) ns) :
    ∃ qs,program (prepare p,rigid (prepare p)) = some qs := by
  let c : Context := (prepare p,rigid (prepare p))
  let xs := (board (prepare p)).map fun ns => alternatives (c,ns)
  have live : xs.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro v used
    obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨q,eq⟩ := alternatives_total (bound ns listed)
    rw [eq]
    rfl
  change ∃ qs,collect xs = some qs
  exact ⟨_,ite_eq_left live⟩

private theorem summarize_of_pair {q : Packet} {pair : Choices} (hit : alternatives q = some pair) :
    summarize q = fuse pair.1 pair.2 := by
  unfold alternatives at hit
  unfold summarize
  cases read : pick (q.1.1.1,q.2) q.1.1.2 with
  | none => simp only [read,Option.map_none,reduceCtorEq] at hit
  | some x =>
    have eq : (phase q x false,phase q x true) = pair := by
      simpa only [read,Option.map_some,Option.some.injEq] using hit
    subst pair
    rfl

private theorem pair_of_summarize {q : Packet} {H : Equations} (hit : summarize q = some H) :
    ∃ r,alternatives q = some r := by
  unfold summarize at hit
  unfold alternatives
  cases read : pick (q.1.1.1,q.2) q.1.1.2 with
  | none => simp only [read,Option.bind,reduceCtorEq] at hit
  | some x => exact ⟨_,rfl⟩

theorem solve_prepared_total_of_absolute {p : Pattern}
    (ready : ∀ ns ∈ board (prepare p), ∃ H,summarize ((prepare p,rigid (prepare p)),ns) = some H) :
    ∃ b,solvePrepared (prepare p) = some b := by
  let c : Context := (prepare p,rigid (prepare p))
  let xs := (board (prepare p)).map fun ns => alternatives (c,ns)
  let qs := xs.map fun v => v.getD ([],[])
  have allLive : xs.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro v used
    obtain ⟨ns,h,rfl⟩ := List.mem_map.mp used
    obtain ⟨H,hit⟩ := ready ns h
    obtain ⟨q,qEq⟩ := pair_of_summarize hit
    rw [qEq]
    rfl
  have found : program c = some qs := ite_eq_left allLive
  have every (q : Choices) (used : q ∈ qs) : ∃ H,fuse q.1 q.2 = some H := by
    obtain ⟨v,inList,rfl⟩ := List.mem_map.mp used
    obtain ⟨ns,h,rfl⟩ := List.mem_map.mp inList
    obtain ⟨r,eq⟩ := has_choice allLive (List.mem_map_of_mem (f := fun ns => alternatives (c,ns)) h)
    obtain ⟨H,summary⟩ := ready ns h
    have fused := (summarize_of_pair eq).symm.trans summary
    rw [eq]
    exact ⟨H,fused⟩
  change ∃ b,(if (build (frame p)).1 then some false else (program c).bind solveBoard) = some b
  split
  · exact ⟨false,rfl⟩
  · rw [found,Option.bind]
    exact solve_board_total_of_absolute every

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
    cases h : program (prepare p,rigid (prepare p)) with
    | none => simp only [h,Option.bind,reduceCtorEq] at got
    | some qs =>
      have solved : solveBoard qs = some b := by simpa only [h,Option.bind] using got
      exact (solve_board_exact solved).trans ((exists_congr (program_exact h)).trans
        ((and_iff_right sat).symm.trans (coherent_board_exact p)))

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual
