import ResidualIncidenceGuardedContext
import ResidualFourCubeGuardedContextBarrier

namespace CanonicalResidual.IncidenceGuarded

open Cslib.Logic.PL
open BoundaryStates (Fits MajorityClosed majority)

private def terms : FourCube.Quad :=
  ([(1,false),(2,false),(3,true)],
    [(0,false),(1,false)],
    [(1,true),(2,false),(3,false)],
    [(0,false),(2,true),(3,false)])

private def frame : CNF Nat := [[(0,true),(2,true)]]

private def extra (sign : Bool) : Clause Nat := [(0,sign),(1,true),(3,true)]

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat :=
  t.map fun l => [(4,!x),(5,!y),l]

private def raw (sign : Bool) : CNF Nat :=
  rawPart false false terms.1 ++ rawPart false true terms.2.1 ++
    rawPart true false terms.2.2.1 ++ rawPart true true terms.2.2.2 ++ frame ++ [extra sign]

theorem actual_guard_extracted (sign : Bool) :
    query (raw sign,4,5) = (frame,[extra sign],terms) := by
  cases sign <;> rfl

private def testFits (a : Nat → Bool) (t : Clause Nat) : Bool := t.all (Literal.eval a)

private theorem testFits_exact (a : Nat → Bool) (t : Clause Nat) :
    testFits a t = true ↔ Fits a t := by
  simp [testFits,Fits,List.all_eq_true,Literal.eval_eq_true_iff]

private def examples : List (List Nat) := [[0,3],[2,3],[0,1],[1,2]]

private def essential (sign : Bool) (t : Clause Nat) (a : List Nat) : Bool :=
  ((frame ++ [extra sign]).eval a.contains && testFits a.contains t) &&
    (FourCube.terms terms).all (fun u => (u == t) || !testFits a.contains u)

theorem all_four_essential (sign : Bool) : ∀ t ∈ FourCube.terms terms, ∃ a : Nat → Bool,
    (frame ++ [extra sign]).eval a = true ∧ Fits a t ∧
      ∀ u ∈ FourCube.terms terms, u ≠ t → ¬ Fits a u := by
  have all : (FourCube.terms terms).all (fun t => examples.any (essential sign t)) = true := by
    cases sign <;> decide +kernel
  intro t ht
  obtain ⟨a,_,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp all t ht)
  simp only [essential,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,testFits_exact] at found
  exact ⟨a.contains,found.1.1,found.1.2,fun u hu ne => (found.2 u hu).resolve_left ne⟩

private def testProfile (q : FourCube.Guarded.Query) (a : Nat → Bool) : Bool :=
  q.1.eval a && q.2.1.eval a && (FourCube.terms q.2.2).any (testFits a)

private theorem testProfile_exact (q : FourCube.Guarded.Query) (a : Nat → Bool) :
    testProfile q a = true ↔ FourCube.Guarded.Holds q a := by
  simp only [testProfile,FourCube.Guarded.Holds,FourCube.Models,
    Bool.and_eq_true,List.any_eq_true,testFits_exact,and_assoc]

private theorem profileCounter (q : FourCube.Guarded.Query) (a b c : List Nat)
    (left : testProfile q a.contains = true) (mid : testProfile q b.contains = true)
    (right : testProfile q c.contains = true)
    (bad : testProfile q (fun v => majority (a.contains v) (b.contains v) (c.contains v)) = false) :
    ¬ MajorityClosed (FourCube.Guarded.Holds q) := by
  intro closed
  have model := closed _ _ _
    ((testProfile_exact ..).mp left) ((testProfile_exact ..).mp mid) ((testProfile_exact ..).mp right)
  exact Bool.false_ne_true (bad.symm.trans ((testProfile_exact ..).mpr model))

theorem four_phases_alone_fail : ¬ MajorityClosed (FourCube.Guarded.Holds (frame,[],terms)) :=
  profileCounter _ [0,1] [2] [0,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extra_alone_fails : ¬ MajorityClosed (fun a => (frame ++ [extra true]).eval a = true) := by
  intro closed
  apply profileCounter (frame,[extra true],([],[],[],[])) [0] [1,2] [2,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq (a : Nat → Bool) : FourCube.Guarded.Holds (frame,[extra true],([],[],[],[])) a ↔
      (frame ++ [extra true]).eval a = true := by
    simp [FourCube.Guarded.Holds,FourCube.Models,FourCube.terms,Fits,CNF.eval_append]
  intro a b c ha hb hc
  exact (eq _).mpr (closed a b c ((eq _).mp ha) ((eq _).mp hb) ((eq _).mp hc))

theorem flipped_no_binary (g : CNF Nat) (short : FourCube.Context.Binary g) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (FourCube.Guarded.scope (frame,[extra false],terms)) a ↔
      FourCube.Guarded.Holds (frame,[extra false],terms) a := by
  intro repr
  apply profileCounter (frame,[extra false],terms) [0,1] [2] [0,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro a b c ha hb hc
  exact (repr _).mp (BinaryCoreSummary.projected_majority _ _ short a b c
    ((repr _).mpr ha) ((repr _).mpr hb) ((repr _).mpr hc))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 7600000 in
theorem raw_guard_recovered : IncidenceContext.binary (raw true) = none ∧ binary 1 (raw true) = some true := by
  decide +kernel

theorem staged_guard_recovered : probe 1 (raw true) = some true :=
  probe_of_binary raw_guard_recovered.2

end CanonicalResidual.IncidenceGuarded
