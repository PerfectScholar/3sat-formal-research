import ResidualChoiceFrontierCutSolver

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue

open Finset Relation
open scoped BigOperators

section Cost

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Number of relation tests in explicit expanding scans. Each reached vertex is
tested against every vertex, as in the filters defining one expansion. -/
def probeCount (r : X → X → Prop) [DecidableRel r] : Nat → Finset X → Nat
  | 0,_ => 0
  | k+1,s => s.card * Fintype.card X + probeCount r k (expand r s)

theorem probeCount_bound (r : X → X → Prop) [DecidableRel r] (k : Nat) (s : Finset X) :
    probeCount r k s ≤ k*(Fintype.card X)^2 := by
  induction k generalizing s with
  | zero => simp [probeCount]
  | succ k ih =>
    change s.card * Fintype.card X + probeCount r k (expand r s) ≤ _
    have first := Nat.mul_le_mul_right (Fintype.card X) (card_le_univ s)
    have total := Nat.add_le_add first (ih (expand r s))
    simpa only [Nat.succ_mul,pow_two,Nat.add_comm] using total

end Cost

def codeLimit {n : Nat} (h : Scopes n) (cap degree : Nat) : Nat :=
  ((cap+1)*((uses h univ).card+1)^cap)*2^(cap*degree)

def catalogueProbes {n : Nat} (h : Scopes n) (cap : Nat) : Nat :=
  ∑ q ∈ codes h cap,probeCount (Overlap h q.1) n q.2

def graphProbes {n : Nat} (h : Scopes n) (cap : Nat) : Nat :=
  probeCount AddEdge (Fintype.card (Node h cap)) {start h cap}

theorem catalogueProbes_bound {n : Nat} (h : Scopes n) (cap degree : Nat)
    (bounded : ∀ v,(incident h v).card ≤ degree) :
    catalogueProbes h cap ≤ codeLimit h cap degree * n^3 := by
  calc
    catalogueProbes h cap ≤ ∑ _q ∈ codes h cap,n^3 := by
      apply sum_le_sum
      intro q _
      have limit := probeCount_bound (Overlap h q.1) n q.2
      simpa only [Fintype.card_fin,pow_succ',show (3 : Nat) = 2+1 from rfl] using limit
    _ = (codes h cap).card*n^3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (codes_bound h cap degree bounded)

theorem graphProbes_bound {n : Nat} (h : Scopes n) (cap degree : Nat)
    (bounded : ∀ v,(incident h v).card ≤ degree) :
    graphProbes h cap ≤ (2+codeLimit h cap degree)^3 := by
  have count := probeCount_bound AddEdge (Fintype.card (Node h cap)) {start h cap}
  have reform : graphProbes h cap ≤ (Fintype.card (Node h cap))^3 := by
    rw [pow_succ']
    exact count
  have vertices : Fintype.card (Node h cap) = (catalogue h cap).card := by
    exact Fintype.card_ofFinset (catalogue h cap) (fun _ => Iff.rfl)
  rw [vertices] at reform
  exact reform.trans (Nat.pow_le_pow_left (catalogue_bound h cap degree bounded) _)

theorem scheduling_probes_bound {n : Nat} (h : Scopes n) (cap degree : Nat)
    (bounded : ∀ v,(incident h v).card ≤ degree) :
    catalogueProbes h cap + graphProbes h cap +
      unwindProbes (reachable h cap) n (finish h cap) ≤
        codeLimit h cap degree * n^3 + (2+codeLimit h cap degree)^3 + n^2 := by
  rw [pow_two n]
  exact Nat.add_le_add
    (Nat.add_le_add (catalogueProbes_bound h cap degree bounded) (graphProbes_bound h cap degree bounded))
    (unwindProbes_bound _ _ _)

namespace Examples

private def singletonWord (cols : List Nat) : Table := (cols,[cols.map fun _ => none])

private def r0 : Table := singletonWord [0,4]
private def r1 : Table := singletonWord [0,3]
private def r2 : Table := singletonWord [3,4]
private def r3 : Table := singletonWord [0,1,4]
private def r4 : Table := singletonWord [1,4]
private def r5 : Table := singletonWord [2,4]

private def goodCut : Order.State := ([r3,r4],[r0,r1,r2,r5])
private def badCut : Order.State := ([r0,r5],[r1,r2,r3,r4])

theorem same_boundary_different_continuations :
    (goodCut.1 ++ goodCut.2).Perm (badCut.1 ++ badCut.2) ∧
    goodCut.1.length = badCut.1.length ∧
    (Order.live goodCut.1 goodCut.2).toFinset = (Order.live badCut.1 badCut.2).toFinset ∧
    Order.Width 2 ([r4],[r0,r1,r2,r3,r5]) ∧ Order.Width 2 goodCut ∧
    Order.Width 2 ([r5],[r0,r1,r2,r3,r4]) ∧ Order.Width 2 badCut ∧
    Order.Feasible 2 goodCut ∧ ¬Order.Feasible 2 badCut := by
  refine ⟨by decide +kernel,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,?_⟩
  · exact ⟨[r0,r1,r2,r5],.refl _,.cons (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.nil _))))⟩
  · rintro ⟨order,perm,valid⟩
    cases order with
    | nil =>
      have length := perm.length_eq
      simp [badCut] at length
    | cons t ts =>
      obtain ⟨used,small,_⟩ := Order.start_move perm valid
      change t ∈ [r1,r2,r3,r4] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl
      · exact (by decide +kernel : ¬Order.Width 2 (Order.move badCut r1)) small
      · exact (by decide +kernel : ¬Order.Width 2 (Order.move badCut r2)) small
      · exact (by decide +kernel : ¬Order.Width 2 (Order.move badCut r3)) small
      · exact (by decide +kernel : ¬Order.Width 2 (Order.move badCut r4)) small

private def branchingPath : Network :=
  [singletonWord [0],singletonWord [3],singletonWord [0,1,2],singletonWord [1,2,3]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem catalogue_recovers_width_two_order :
    decideTables 2 branchingPath = none ∧ decideWithCatalogue 2 branchingPath = some true := by
  decide +kernel

private def singleHub (n : Nat) : Scopes n := fun _ => {0}

theorem singleHub_exponential_cuts (n : Nat) :
    (catalogue (singleHub n) 1).card = 2^n := by
  have connected : Connected (singleHub n) := by
    intro i j
    exact .single (by change (({0} ∩ {0}) \ ∅ : Finset Nat).Nonempty; decide)
  have one (s : Cut n) : (boundary (singleHub n) s).card ≤ 1 := by
    have sub : boundary (singleHub n) s ⊆ ({0} : Finset Nat) := by
      intro v hv
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp (mem_inter.mp hv).1
      exact hit
    simpa using card_le_card sub
  have allCuts : catalogue (singleHub n) 1 = (univ : Cut n).powerset := by
    ext s
    simp only [mem_powerset,subset_univ,iff_true]
    exact catalogue_complete connected (one s)
  rw [allCuts,card_powerset]
  simp

end Examples
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue
