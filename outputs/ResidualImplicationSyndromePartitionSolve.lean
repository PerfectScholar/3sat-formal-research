import ResidualImplicationSyndromePartition
import ResidualImplicationSyndromeSharedNative
import ResidualImplicationSyndromeOracle
import ResidualBinaryFrameSharedProjectionNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open AffineBinaryAbsorption (binary)
open BinaryFrameMonomials.SharedProjection (trim trim_sat trim_width)
open PairProjectionSupport (lists)

set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

def meet (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some false) then some false
  else if xs.contains none then none else some true

theorem meet_domain (xs : List (Option Bool)) :
    (meet xs).isSome = true ↔ some false ∈ xs ∨ none ∉ xs := by
  by_cases no : some false ∈ xs <;> by_cases pending : none ∈ xs <;> simp [meet,no,pending]

def decideParts (k : Nat) (qs : List Query) : Option Bool :=
  meet (qs.map (SharedFrame.solveRank k))

theorem decideParts_exact {k : Nat} {qs : List Query} {b : Bool}
    (hit : decideParts k qs = some b) :
    b = true ↔ ∀ p ∈ qs, Satisfiable p := by
  let answers := qs.map (SharedFrame.solveRank k)
  change meet answers = some b at hit
  by_cases failed : some false ∈ answers
  · obtain ⟨p,hp,refuted⟩ := List.mem_map.mp failed
    have no : ¬ Satisfiable p := fun model =>
      Bool.false_ne_true ((SharedFrame.solveRank_exact refuted).mpr model)
    have bit : false = b := by simpa [meet,failed] using hit
    subst b
    simp only [Bool.false_eq_true,false_iff]
    exact fun all => no (all p hp)
  · by_cases pending : none ∈ answers
    · simp [meet,failed,pending] at hit
    · have bit : true = b := by simpa [meet,failed,pending] using hit
      subst b
      simp only [true_iff]
      intro p hp
      have used := List.mem_map_of_mem (f := SharedFrame.solveRank k) hp
      cases out : SharedFrame.solveRank k p with
      | none => exact (pending (out ▸ used)).elim
      | some accepted =>
        cases accepted with
        | false => exact (failed (out ▸ used)).elim
        | true => exact (SharedFrame.solveRank_exact out).mp rfl

theorem decideParts_total {k : Nat} {qs : List Query}
    (total : ∀ p ∈ qs, (SharedFrame.solveRank k p).isSome = true) :
    (decideParts k qs).isSome = true :=
  (meet_domain _).mpr (Or.inr fun pending => by
    obtain ⟨p,hp,missed⟩ := List.mem_map.mp pending
    have yes := total p hp
    rw [missed] at yes
    contradiction)

def run (k : Nat) (q : Query) : Option Bool :=
  if q.2.all binary then decideParts k (layout (trim q)) else none

theorem run_exact {k : Nat} {q : Query} {b : Bool} (hit : run k q = some b) :
    b = true ↔ Satisfiable q := by
  by_cases ready : q.2.all binary = true
  · have width : ∀ r ∈ q.2,r.length ≤ 2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp ready r hr)
    have read : decideParts k (layout (trim q)) = some b := by simpa [run,ready] using hit
    exact ((decideParts_exact read).trans (layout_sat (trim q))).trans (trim_sat width)
  · simp [run,ready] at hit

theorem run_total {k : Nat} {q : Query}
    (width : ∀ r ∈ q.2,r.length ≤ 2)
    (localTotal : ∀ p ∈ layout (trim q), (SharedFrame.solveRank k p).isSome = true) :
    (run k q).isSome = true := by
  have narrow : q.2.all binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  simpa [run,narrow] using decideParts_total localTotal

theorem run_total_localRank {k : Nat} {q : Query}
    (width : ∀ r ∈ q.2,r.length ≤ 2)
    (bounded : ∀ p ∈ layout (trim q),
      ∃ chosen, chosen.length ≤ k ∧
        AffineRelativeBasis.Presents (AffineFrameConsequences.hull p.2)
          (AffineRelativeBasis.project p).1 chosen) :
    (run k q).isSome = true := by
  apply run_total width
  intro p hp
  rw [SharedFrame.solveRank_agrees,AffineRelativeBasis.solveRank_domain]
  refine ⟨?_,Or.inr (bounded p hp)⟩
  exact fun r hr => trim_width q r (layout_binary_subset hp hr)

theorem candidates_add {k : Nat} (parts : List Query) :
    (parts.map (fun p => (lists k (XORSAT.labels p.1)).length)).sum ≤
      (parts.map (fun p => ((XORSAT.labels p.1).length + 1)^k)).sum := by
  induction parts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (ImplicationSyndrome.Binary.candidate_count k (XORSAT.labels p.1)) ih

def solve (k : Nat) (q : Query) : Option Bool :=
  (run k q).orElse fun _ => SharedFrame.solveRank k q

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ Satisfiable q := by
  cases out : run k q with
  | none => exact SharedFrame.solveRank_exact (by simpa [solve,out] using hit)
  | some c =>
    have same : c = b := by simpa [solve,out] using hit
    subst b
    exact run_exact out

theorem solve_retains {k : Nat} {q : Query} {b : Bool} (old : SharedFrame.solveRank k q = some b) :
    solve k q = some b := by
  cases out : run k q with
  | none => simp [solve,out,old]
  | some c =>
    have same := Bool.eq_iff_iff.mpr ((run_exact out).trans (SharedFrame.solveRank_exact old).symm)
    simp [solve,out,same]

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (solve k (AffineAbsorption.reduce (f,[]))).orElse fun _ => BinaryFrameMonomials.decideCNF k f

theorem decideCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases next : solve k (AffineAbsorption.reduce (f,[])) with
  | none => exact BinaryFrameMonomials.decideCNF_exact (by simpa [decideCNF,next] using hit)
  | some c =>
    have same : c = b := by simpa [decideCNF,next] using hit
    subst b
    exact (solve_exact next).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

end CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition
