import ResidualIncidenceContext

namespace CanonicalResidual.IncidenceContext

open Cslib.Logic.PL

private def terms : FourCube.Quad :=
  ([(2,false),(3,false)],[(0,false),(2,false),(3,true)],
    [(0,false),(1,false),(2,true)],[(0,true),(1,true),(2,true)])

private def frame (sign : Bool) : CNF Nat := [[(1,true),(0,false)],[(1,sign),(2,true)],[(0,false),(3,false)]]

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat :=
  t.map fun l => [(4,!x),(5,!y),l]

private def raw (sign : Bool) : CNF Nat :=
  rawPart false false terms.1 ++ rawPart false true terms.2.1 ++
    rawPart true false terms.2.2.1 ++ rawPart true true terms.2.2.2 ++ frame sign

theorem actual_context_extracted (sign : Bool) : query (raw sign,4,5) = (frame sign,terms) := by
  cases sign <;> decide +kernel

private def testFits (a : List Nat) (t : Clause Nat) : Bool := t.all (Literal.eval a.contains)

private theorem testFits_exact (a : List Nat) (t : Clause Nat) :
    testFits a t = true ↔ BoundaryStates.Fits a.contains t := by
  simp [testFits,BoundaryStates.Fits,List.all_eq_true,Literal.eval_eq_true_iff]

private def examples : List (List Nat) := [[],[3],[2],[0,1,2],[1],[1,3]]

private def witnessed (sign : Bool) (t : Clause Nat) (a : List Nat) : Bool :=
  (frame sign).eval a.contains && testFits a t &&
    (FourCube.terms terms).all (fun u => (u == t) || !testFits a u)

theorem all_four_essential (sign : Bool) : ∀ t ∈ FourCube.terms terms, ∃ a : Nat → Bool,
    (frame sign).eval a = true ∧ BoundaryStates.Fits a t ∧
      ∀ u ∈ FourCube.terms terms, u ≠ t → ¬ BoundaryStates.Fits a u := by
  have all : (FourCube.terms terms).all (fun t => examples.any (witnessed sign t)) = true := by
    cases sign <;> decide +kernel
  intro t ht
  obtain ⟨a,_,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp all t ht)
  simp only [witnessed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,testFits_exact] at found
  exact ⟨a.contains,found.1.1,found.1.2,fun u hu ne => (found.2 u hu).resolve_left ne⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5500000 in
theorem isolated_refuses : FourCube.synth terms = none := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem context_matched : (FourCube.Context.synth (frame false,terms)).isSome = true ∧
    FourCube.Context.synth (frame true,terms) = none := by
  decide +kernel

theorem flipped_no_binary (g : CNF Nat) (short : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (FourCube.Context.scopeNames (frame true,terms)) a ↔
      FourCube.Context.Holds (frame true,terms) a :=
  FourCube.Context.decline_no_binary (fun _ used => by simp [frame] at used; rcases used with rfl | rfl | rfl <;> decide)
    context_matched.2 g short

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem raw_context_recovered : IncidenceSaturated.probe (raw false) = none ∧ binary (raw false) = some true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem staged_context_recovered : probe (raw false) = some true := by
  unfold probe
  rw [raw_context_recovered.1]
  change binary (IncidenceAutarky.residual (raw false)) = some true
  have same : IncidenceAutarky.residual (raw false) = raw false := by decide +kernel
  simpa only [same] using raw_context_recovered.2

end CanonicalResidual.IncidenceContext
