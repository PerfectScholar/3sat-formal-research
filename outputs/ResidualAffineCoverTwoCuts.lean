import ResidualAffineCoverGroupedSaturationSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (sums)

set_option maxRecDepth 14000
set_option maxHeartbeats 4900000

abbrev Answer := Option Bool
abbrev Prefix := (Equations × Eqn) × (Query × Query)

def join (left right : Answer) : Answer :=
  if (left == some true) || (right == some true) then some true
  else if (left == some false) && (right == some false) then some false
  else none

def Correct (result : Answer) (p : Prop) : Prop :=
  ∀ b : Bool,result = some b → (b = true ↔ p)

def cut (q : Query) (e : Eqn) : Query := (e :: q.1,q.2)

def ask (q : Query) : Answer :=
  AffineCoverPairClosure.finish (AffineCoverClosure.close q)

def twoSides (q : Query) (e : Eqn) : Answer :=
  join (ask (cut q e)) (ask (cut q (AffineWidthTwo.negate e)))

def stage (q : Query) (e : Eqn) : Prefix :=
  ((q.1,e),(AffineCoverClosure.close (cut q e),AffineCoverClosure.close (cut q (AffineWidthTwo.negate e))))

def independent (p : Prefix) (e : Eqn) : Bool :=
  let base := p.1.1
  let first := p.1.2
  XORSAT.solve (e :: first :: base) &&
    XORSAT.solve (AffineWidthTwo.negate e :: first :: base) &&
    XORSAT.solve (e :: AffineWidthTwo.negate first :: base) &&
    XORSAT.solve (AffineWidthTwo.negate e :: AffineWidthTwo.negate first :: base)

def after (p : Prefix) (e : Eqn) : Answer :=
  if independent p e then join (twoSides p.2.1 e) (twoSides p.2.2 e) else none

def probe (q : Query) (e f : Eqn) : Answer := after (stage q e) f

def directions (q : Query) : Equations :=
  (q.2.flatten ++ q.2.flatMap (fun d => sums ((select q.1 d).take 2))).dedup

def firstWith (p : Query × Equations) (e : Eqn) : Answer :=
  let cached := stage p.1 e
  p.2.findSome? (after cached)

def scan (q : Query) : Answer :=
  let keys := directions q
  keys.findSome? (firstWith (q,keys))

def fallback (q : Query) : Answer :=
  match AffineCoverPairClosure.finish q with
  | some bit => some bit
  | none => scan q

def run (q : Query) : Answer :=
  fallback (AffineCoverGrouped.Saturation.close q)

theorem join_true (left right : Answer) :
    join left right = some true ↔ left = some true ∨ right = some true := by
  rcases left with _ | a <;> rcases right with _ | b
  · decide
  · cases b <;> decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide

theorem join_false (left right : Answer) :
    join left right = some false ↔ left = some false ∧ right = some false := by
  rcases left with _ | a <;> rcases right with _ | b
  · decide
  · cases b <;> decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide

theorem join_correct {p r : Prop} {left right : Answer}
    (leftOK : Correct left p) (rightOK : Correct right r) : Correct (join left right) (p ∨ r) := by
  intro b hit
  cases b with
  | false =>
    obtain ⟨a,d⟩ := (join_false left right).mp hit
    exact ⟨fun impossible => by contradiction,
      fun either => either.elim (leftOK false a).mpr (rightOK false d).mpr⟩
  | true =>
    apply iff_of_true rfl
    exact ((join_true left right).mp hit).elim
      (fun a => Or.inl ((leftOK true a).mp rfl))
      (fun d => Or.inr ((rightOK true d).mp rfl))

theorem cut_exact (q : Query) (e : Eqn) (a : Assignment) :
    AffineCoverClosure.Holds (cut q e) a ↔ e.Holds a ∧ AffineCoverClosure.Holds q a := by
  simp only [cut,AffineCoverClosure.Holds]
  change (AffineSystem.Holds ([e] ++ q.1) a ∧ _) ↔ _
  rw [holds_append]
  simp [AffineSystem.Holds,and_assoc]

theorem cut_partition (q : Query) (e : Eqn) :
    AffineCoverLeaf.SAT (cut q e) ∨ AffineCoverLeaf.SAT (cut q (AffineWidthTwo.negate e)) ↔
      AffineCoverLeaf.SAT q := by
  constructor
  · rintro (⟨a,h⟩ | ⟨a,h⟩)
    · exact ⟨a,((cut_exact q e a).mp h).2⟩
    · exact ⟨a,((cut_exact q _ a).mp h).2⟩
  · rintro ⟨a,h⟩
    by_cases on : e.Holds a
    · exact Or.inl ⟨a,(cut_exact q e a).mpr ⟨on,h⟩⟩
    · exact Or.inr ⟨a,(cut_exact q _ a).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr on,h⟩⟩

theorem finish_correct (q : Query) : Correct (AffineCoverPairClosure.finish q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  unfold AffineCoverPairClosure.finish at hit
  split at hit
  · rename_i done
    have empty := List.isEmpty_iff.mp done
    have value := Option.some.inj hit
    rw [← value,XORSAT.solve_eq_true_iff]
    simp [AffineCoverLeaf.SAT,empty,XORSAT.Satisfiable]
  · contradiction

theorem ask_correct (q : Query) : Correct (ask q) (AffineCoverLeaf.SAT q) := by
  intro b hit
  exact (finish_correct (AffineCoverClosure.close q) b hit).trans
    (exists_congr (AffineCoverClosure.close_exact q))

theorem twoSides_correct (q : Query) (e : Eqn) : Correct (twoSides q e) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  exact (join_correct (ask_correct (cut q e)) (ask_correct (cut q (AffineWidthTwo.negate e))) bit hit).trans
    (cut_partition q e)

theorem independent_exact (q : Query) (e f : Eqn) :
    independent (stage q e) f = true ↔
      XORSAT.Satisfiable (f :: e :: q.1) ∧
      XORSAT.Satisfiable (AffineWidthTwo.negate f :: e :: q.1) ∧
      XORSAT.Satisfiable (f :: AffineWidthTwo.negate e :: q.1) ∧
      XORSAT.Satisfiable (AffineWidthTwo.negate f :: AffineWidthTwo.negate e :: q.1) := by
  simp only [independent,stage,Bool.and_eq_true,XORSAT.solve_eq_true_iff,and_assoc]

theorem probe_correct (q : Query) (e f : Eqn) : Correct (probe q e f) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  unfold probe after at hit
  split at hit
  · have left : Correct (twoSides (stage q e).2.1 f) (AffineCoverLeaf.SAT (cut q e)) := by
      intro b found
      exact (twoSides_correct _ f b found).trans (exists_congr (AffineCoverClosure.close_exact (cut q e)))
    have right : Correct (twoSides (stage q e).2.2 f) (AffineCoverLeaf.SAT (cut q (AffineWidthTwo.negate e))) := by
      intro b found
      exact (twoSides_correct _ f b found).trans (exists_congr (AffineCoverClosure.close_exact (cut q _)))
    exact (join_correct left right bit hit).trans (cut_partition q e)
  · contradiction

theorem scan_correct (q : Query) : Correct (scan q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  obtain ⟨e,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨f,_,answer⟩ := List.exists_of_findSome?_eq_some found
  exact probe_correct q e f bit answer

theorem scan_keeps_any_pair {q : Query} {e f : Eqn} (he : e ∈ directions q) (hf : f ∈ directions q)
    {bit : Bool} (hit : probe q e f = some bit) : scan q = some bit := by
  cases answer : scan q with
  | none =>
    have missed : firstWith (q,directions q) e = none := (List.findSome?_eq_none_iff.mp answer) e he
    have no : after (stage q e) f = none := (List.findSome?_eq_none_iff.mp missed) f hf
    change after (stage q e) f = some bit at hit
    rw [no] at hit
    contradiction
  | some b =>
    have agree := (scan_correct q b answer).trans (probe_correct q e f bit hit).symm
    rw [Bool.eq_iff_iff.mpr agree]

theorem fallback_correct (q : Query) : Correct (fallback q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  cases old : AffineCoverPairClosure.finish q with
  | some prior => exact finish_correct q bit (by simpa [fallback,old] using hit)
  | none => exact scan_correct q bit (by simpa [fallback,old] using hit)

theorem run_correct (q : Query) : Correct (run q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  exact (fallback_correct _ bit hit).trans (exists_congr (AffineCoverGrouped.Saturation.close_exact q))

theorem run_keeps_prior {q : Query} {bit : Bool} (prior : AffineCoverGrouped.Saturation.run q = some bit) :
    run q = some bit := by
  unfold AffineCoverGrouped.Saturation.run at prior
  simp [run,fallback,prior]

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

