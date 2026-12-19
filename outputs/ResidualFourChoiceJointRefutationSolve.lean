import ResidualFourChoiceJointRefutation

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
namespace JointRefutation

def pick {n : Nat} (edges : Edges n) (live : List (Tag n)) (cache : Cache n) :
    Option (Tag n) × Cache n :=
  firstWith (certify edges live) live cache

theorem pick_sound {n : Nat} (edges : Edges n) (live : List (Tag n)) (cache : Cache n)
    (sound : CacheSound edges cache) :
    CacheSound edges (pick edges live cache).2 ∧
      (∀ old, (pick edges live cache).1 = some old → old ∈ live ∧ CoversModels edges live old) := by
  obtain ⟨next,found,_⟩ := firstWith_spec (certify edges live) (CacheSound edges)
    (CoversModels edges live) (fun _ => False)
    (fun old state valid => ⟨(certify_sound edges live old state valid).1,
      (certify_sound edges live old state valid).2,False.elim⟩) live cache sound
  exact ⟨next,found⟩

def cycleFuel {n : Nat} (edges : Edges n) :
    Nat → List (Tag n) → Cache n → List (Tag n) × Cache n
  | 0, live, cache => (live,cache)
  | k+1, live, cache =>
      let result := pick edges live cache
      match result.1 with
      | none => (live,result.2)
      | some old => cycleFuel edges k (eraseChoice live old) result.2

theorem cycleFuel_exact {n : Nat} (edges : Edges n) (k : Nat) (live : List (Tag n))
    (cache : Cache n) (legal : viable edges live) (sound : CacheSound edges cache) :
    CacheSound edges (cycleFuel edges k live cache).2 ∧
      ((∃ w, modelWith edges (cycleFuel edges k live cache).1 w) ↔ ∃ w, modelWith edges live w) := by
  induction k generalizing live cache with
  | zero => exact ⟨sound,Iff.rfl⟩
  | succ k ih =>
      obtain ⟨next,correct⟩ := pick_sound edges live cache sound
      cases chosen : (pick edges live cache).1 with
      | none => simpa [cycleFuel,chosen] using next
      | some old =>
          obtain ⟨_,covers⟩ := correct old chosen
          have fits : viable edges (eraseChoice live old) :=
            fun t ht => legal t ((eraseChoice_mem ..).mp ht).1
          obtain ⟨later,exactCycle⟩ := ih (eraseChoice live old) (pick edges live cache).2 fits next
          exact ⟨by simpa [cycleFuel,chosen] using later,
            by simpa [cycleFuel,chosen] using exactCycle.trans (eraseChoice_exact_of_cover legal covers)⟩

def cycle {n : Nat} (edges : Edges n) : List (Tag n) :=
  let live := initial edges
  (cycleFuel edges live.length live []).1

theorem cycle_exact {n : Nat} (edges : Edges n) :
    (∃ w, modelWith edges (cycle edges) w) ↔ ∃ w, original edges w :=
  (cycleFuel_exact edges _ _ [] (initial_viable edges) (by simp [CacheSound])).2.trans
    (exists_congr (initial_exact edges))

-- Count the full blocker trees scanned in one pass, ignoring branches saved
-- by early exits or shared refutations.
def sweepNodes {n : Nat} (edges : Edges n) (live : List (Tag n)) : Nat :=
  (live.map fun old =>
    searchNodes ((options live old).map (fun a => blockers edges (neighbors edges live old) (old.1,a)))).sum

theorem sweepNodes_bound {n : Nat} (edges : Edges n) (live : List (Tag n)) :
    sweepNodes edges live ≤ live.length * (live.length+1)^3 := by
  let cost (old : Tag n) :=
    searchNodes ((options live old).map (fun a => blockers edges (neighbors edges live old) (old.1,a)))
  change (live.map cost).sum ≤ _
  have bound (xs : List (Tag n)) : (xs.map cost).sum ≤ xs.length * (live.length+1)^3 := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        rw [Nat.add_comm]
        exact Nat.add_le_add ih (obstruction_node_bound edges live t)
  exact bound live

-- Charge every blocker-tree node in each actual pass, including unvisited
-- branches. This measurement is separate from the executable solver.
def cycleNodes {n : Nat} (edges : Edges n) :
    Nat → List (Tag n) → Cache n → Nat
  | 0, _, _ => 0
  | k+1, live, cache =>
      let result := pick edges live cache
      sweepNodes edges live + match result.1 with
        | none => 0
        | some old => cycleNodes edges k (eraseChoice live old) result.2

theorem cycleNodes_bound {n : Nat} (edges : Edges n) (k cap : Nat)
    (live : List (Tag n)) (cache : Cache n) (small : live.length ≤ cap) :
    cycleNodes edges k live cache ≤ k * (cap * (cap+1)^3) := by
  induction k generalizing live cache with
  | zero => simp [cycleNodes]
  | succ k ih =>
      have pass := (sweepNodes_bound edges live).trans
        (Nat.mul_le_mul small (Nat.pow_le_pow_left (Nat.succ_le_succ small) 3))
      cases chosen : (pick edges live cache).1 with
      | none =>
          simp only [cycleNodes,chosen,Nat.add_zero]
          refine pass.trans ?_
          rw [Nat.succ_mul]
          exact Nat.le_add_left _ _
      | some old =>
          have less : (eraseChoice live old).length ≤ cap :=
            (List.length_filter_le _ _).trans small
          simp only [cycleNodes,chosen]
          rw [Nat.succ_mul,Nat.add_comm]
          exact Nat.add_le_add (ih _ _ less) pass

theorem cycleSearchEnvelope {n : Nat} (edges : Edges n) :
    cycleNodes edges (initial edges).length (initial edges) [] ≤
      (4*n) * ((4*n) * (4*n+1)^3) := by
  have small := shrink_round_bound edges
  exact (cycleNodes_bound edges _ _ _ _ small).trans (Nat.mul_le_mul_right _ small)

def solveWithJointRefutation {n : Nat} (edges : Edges n) : Option Bool :=
  let reduced := Transport.quotient edges (Transport.discover edges)
  (solvePrunedBy cycle reduced).orElse (fun _ => solveWithReplacement edges)

theorem solveWithJointRefutation_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveWithJointRefutation edges = some b) : b = true ↔ ∃ w, original edges w := by
  let q := Transport.quotient edges (Transport.discover edges)
  cases tested : solvePrunedBy cycle q with
  | none =>
      exact solveWithReplacement_exact (by simpa [solveWithJointRefutation,q,tested] using answer)
  | some c =>
      have eq : c = b := by simpa [solveWithJointRefutation,q,tested] using answer
      exact (solvePrunedBy_exact cycle_exact (eq ▸ tested)).trans (Transport.quotient_exact edges)

theorem solveWithJointRefutation_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveWithJointRefutation edges = some b) :
    b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveWithJointRefutation_exact answer).trans (splitWithEdges_exact edges).symm

end JointRefutation
end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
