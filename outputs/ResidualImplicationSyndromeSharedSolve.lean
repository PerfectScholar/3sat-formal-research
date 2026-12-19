import ResidualImplicationSyndromeSharedFrame
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open AffineBinaryAbsorption (binary)

set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

def fits (k : Nat) (q : Query) : Bool := q.2.all binary && decide (q.1.length ≤ k)

theorem fits_exact (k : Nat) (q : Query) :
    fits k q = true ↔ q.1.length ≤ k ∧ ∀ r ∈ q.2,r.length ≤ 2 := by
  simp [fits,binary,List.all_eq_true,and_comm]

def inconsistent (p : Prepared) : Bool := p.2.1.1.2.1

def solveRaw (k : Nat) (q : Query) : Option Bool :=
  if fits k q then
    let p := prepare q
    some (if inconsistent p then false else (pick k p).isSome)
  else none

theorem solveRaw_domain (k : Nat) (q : Query) :
    (solveRaw k q).isSome = true ↔ q.1.length ≤ k ∧ ∀ r ∈ q.2,r.length ≤ 2 := by
  rw [← fits_exact]
  simp [solveRaw]

theorem solveRaw_exact {k : Nat} {q : Query} {b : Bool} (hit : solveRaw k q = some b) :
    b = true ↔ Satisfiable q := by
  unfold solveRaw at hit
  split at hit
  · rename_i ready
    obtain ⟨small,short⟩ := (fits_exact _ _).mp ready
    have dead : inconsistent (prepare q) = true ↔ ¬q.2.Satisfiable :=
      PinSummary.ExteriorScope.GuardImplicationTable.conflict_exact short
    by_cases clash : inconsistent (prepare q) = true
    · have same : false = b := by simpa [clash] using hit
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,_,valid⟩
      exact (dead.mp clash) ⟨a,valid⟩
    · have sat : q.2.Satisfiable := by
        by_contra bad
        exact clash (dead.mpr bad)
      obtain ⟨a,valid⟩ := sat
      have mem : q.2 ∈ TwoSAT := (mem_TwoSAT).mpr ⟨short,a,valid⟩
      have anchor : q.2.eval (BinaryFrameMonomials.center q.2).contains = true := by
        rw [BinaryFrameMonomials.center_reads]
        exact TwoSAT.eval_assignment_of_mem mem
      have same : (pick k (prepare q)).isSome = b := by simpa [clash] using hit
      exact same ▸ pick_exact short small anchor
  · contradiction

theorem solveRaw_agrees (k : Nat) (q : Query) :
    solveRaw k q = AffineRelativeBasis.solveBudget k q := by
  have available : (solveRaw k q).isSome = true ↔
      (AffineRelativeBasis.solveBudget k q).isSome = true :=
    (solveRaw_domain k q).trans (AffineRelativeBasis.solveBudget_domain k q).symm
  cases a : solveRaw k q with
  | none =>
    cases b : AffineRelativeBasis.solveBudget k q with
    | none => rfl
    | some c => simp [a,b] at available
  | some c =>
    cases b : AffineRelativeBasis.solveBudget k q with
    | none => simp [a,b] at available
    | some d =>
      exact congrArg some (Bool.eq_iff_iff.mpr ((solveRaw_exact a).trans (AffineRelativeBasis.solveBudget_exact b).symm))

def solveGiven (k : Nat) (q : Query) (h : Equations) : Option Bool :=
  if XORSAT.solve (q.1 ++ h) then solveRaw k (AffineRelativeBasis.select h q.1,q.2) else some false

def solveRank (k : Nat) (q : Query) : Option Bool :=
  if q.2.all binary then solveGiven k (AffineRelativeBasis.project q) (AffineFrameConsequences.hull q.2) else none

theorem solveRank_agrees (k : Nat) (q : Query) :
    solveRank k q = AffineRelativeBasis.solveRank k q := by
  simp only [solveRank,AffineRelativeBasis.solveRank,solveGiven,AffineRelativeBasis.solveGiven,solveRaw_agrees]

theorem solveRank_exact {k : Nat} {q : Query} {b : Bool} (hit : solveRank k q = some b) :
    b = true ↔ Satisfiable q :=
  AffineRelativeBasis.solveRank_exact ((solveRank_agrees k q).symm.trans hit)

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (solveRank k (AffineAbsorption.reduce (f,[]))).orElse fun _ => BinaryFrameMonomials.decideCNF k f

theorem decideCNF_agrees (k : Nat) (f : CNF Nat) :
    decideCNF k f = AffineRelativeBasis.decideCNF k f := by
  simp only [decideCNF,solveRank_agrees,AffineRelativeBasis.decideCNF]
  cases AffineRelativeBasis.solveRank k (AffineAbsorption.reduce (f,[])) <;> rfl

theorem decideCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable :=
  AffineRelativeBasis.decideCNF_exact ((decideCNF_agrees k f).symm.trans hit)

end CanonicalResidual.ImplicationSyndrome.SharedFrame
