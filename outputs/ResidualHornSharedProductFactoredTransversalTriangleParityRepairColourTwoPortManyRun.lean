import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortMany
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulationNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection.Discovery (Cut pairs mem_pairs)
open ConditionalMass (surviving)

set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

abbrev Agrees (answer : Option Nat) (target : Nat) :=
  ∀ {n}, answer = some n → n = target

def productReport (xs : List (Option Nat)) : Option Nat :=
  if xs.any (· == some 0) then some 0
  else if xs.all Option.isSome then some ((xs.map (·.getD 0)).prod)
  else none

private theorem factor_zero {xs : List (Option Nat)} {ys : List Nat}
    (aligned : List.Forall₂ Agrees xs ys) (zero : some 0 ∈ xs) : ys.prod = 0 := by
  induction aligned with
  | nil => simp at zero
  | @cons x y xs ys atHead _ ih =>
    rcases List.mem_cons.mp zero with head | tail
    · rw [List.prod_cons,← atHead head.symm,Nat.zero_mul]
    · rw [List.prod_cons,ih tail,Nat.mul_zero]

private theorem factors_known {xs : List (Option Nat)} {ys : List Nat}
    (aligned : List.Forall₂ Agrees xs ys) (known : xs.all Option.isSome = true) :
    xs.map (·.getD 0) = ys := by
  induction aligned with
  | nil => rfl
  | @cons x y xs ys atHead _ ih =>
    have both := Bool.and_eq_true_iff.mp known
    rw [List.map_cons,ih both.2]
    cases value : x with
    | none => simp [value] at both
    | some n => simp [atHead value]

theorem product_report_exact {xs : List (Option Nat)} {ys : List Nat}
    (aligned : List.Forall₂ Agrees xs ys) : Agrees (productReport xs) ys.prod := by
  intro n returned
  unfold productReport at returned
  split at returned
  · rename_i zero
    have found := List.any_eq_true.mp zero
    obtain ⟨x,used,eq⟩ := found
    exact (Option.some.inj returned).symm.trans
      (factor_zero aligned ((beq_iff_eq.mp eq) ▸ used)).symm
  · split at returned
    · rename_i known
      exact (Option.some.inj returned).symm.trans (congrArg List.prod (factors_known aligned known))
    · contradiction

theorem product_all_known {xs : List (Option Nat)} (known : xs.all Option.isSome = true) :
    ∃ n, productReport xs = some n := by
  unfold productReport
  split
  · exact ⟨0,rfl⟩
  · exact ⟨_,rfl⟩

def reportsOn (localCount : Counter) (ports : Edge) (parts : List ColourGraph) (same : Bool) : Option Nat :=
  productReport (parts.map fun g => localCount (g,ports,same))

def phaseReports (localCount : Counter) (q : Cut) (same : Bool) : Option Nat :=
  reportsOn localCount q.2 (partsToCount q) same

theorem phase_reports_exact {localCount : Counter} (exact : ExactCounter localCount)
    {q : Cut} (live : Ports q.1 q.2) (different : q.2.1 ≠ q.2.2) (scope : Scoped q.1)
    (same : Bool) : Agrees (phaseReports localCount q same) (phaseCount live same) := by
  rw [pieces_phase_factor live different scope]
  apply product_report_exact
  unfold partsToCount factors
  rw [List.map_cons,List.map_map]
  refine List.Forall₂.cons (fun hit => exact _ hit) ?_
  generalize pieces q = rs
  induction rs with
  | nil => exact List.Forall₂.nil
  | cons h t ih =>
    exact List.Forall₂.cons (fun hit => exact (innerPorts q.1 q.2 h) hit) ih

theorem phase_reports_of_small (cap : Nat) {q : Cut} (different : q.2.1 ≠ q.2.2)
    (small : ∀ r ∈ pieces q, r.length ≤ cap) (same : Bool) :
    ∃ n, phaseReports (boundedCount cap) q same = some n := by
  apply product_all_known
  apply List.all_eq_true.mpr
  intro a used
  obtain ⟨g,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨n,hit⟩ := bounded_count_available different (counted_parts_scoped listed) (counted_parts_budget small listed)
    (same := same)
  simp [hit]

def weightedTotal (p : Option Nat × Option Nat) : Option Nat :=
  if p.1.isSome && p.2.isSome then some (3 * p.1.getD 0 + 6 * p.2.getD 0) else none

def decidePhases (p : Option Nat × Option Nat) : Option Bool :=
  if decide (0 < p.1.getD 0) || decide (0 < p.2.getD 0) then some true
  else if p.1.isSome && p.2.isSome then some false else none

private theorem weighted_exact {a b : Option Nat} {x y : Nat}
    (left : Agrees a x) (right : Agrees b y) : Agrees (weightedTotal (a,b)) (3*x+6*y) := by
  intro n hit
  cases a <;> cases b <;> simp [weightedTotal] at hit
  rw [← hit,left rfl,right rfl]

private theorem phase_decision_exact {a b : Option Nat} {x y : Nat}
    (left : Agrees a x) (right : Agrees b y) {value : Bool}
    (hit : decidePhases (a,b) = some value) :
    value = true ↔ 0 < 3*x+6*y := by
  cases a with
  | none =>
    cases b with
    | none => simp [decidePhases] at hit
    | some h =>
      have yes : 0 < h := by
        by_contra no
        simp [decidePhases,no] at hit
      have hv : value = true := by simpa [decidePhases,yes] using hit.symm
      have positive : 0 < y := (right rfl) ▸ yes
      simp [hv,show 0 < 3*x+6*y by omega]
  | some h =>
    cases b with
    | none =>
      have yes : 0 < h := by
        by_contra no
        simp [decidePhases,no] at hit
      have hv : value = true := by simpa [decidePhases,yes] using hit.symm
      have positive : 0 < x := (left rfl) ▸ yes
      simp [hv,show 0 < 3*x+6*y by omega]
    | some k =>
      have equalLeft := left rfl
      have equalRight := right rfl
      subst x
      subst y
      by_cases positive : 0 < h ∨ 0 < k
      · have hv : value = true := by simpa [decidePhases,positive] using hit.symm
        simp [hv,show 0 < 3*h+6*k by omega]
      · have hv : value = false := by simpa [decidePhases,positive] using hit.symm
        simp [hv,show ¬0 < 3*h+6*k by omega]

def bothReports (localCount : Counter) (q : Cut) : Option Nat × Option Nat :=
  let parts := partsToCount q
  (reportsOn localCount q.2 parts true,reportsOn localCount q.2 parts false)

def countPair (localCount : Counter) (q : Cut) : Option Nat := weightedTotal (bothReports localCount q)

def solvePair (localCount : Counter) (q : Cut) : Option Bool := decidePhases (bothReports localCount q)

def countGraphMany (localCount : Counter) (g : ColourGraph) : Option Nat :=
  (pairs g).findSome? fun e => countPair localCount (g,e)

def solveGraphMany (localCount : Counter) (g : ColourGraph) : Option Bool :=
  (pairs g).findSome? fun e => solvePair localCount (g,e)

theorem count_graph_many_exact {localCount : Counter} (exact : ExactCounter localCount)
    {g : ColourGraph} (scope : Scoped g) : Agrees (countGraphMany localCount g) (colourings g).card := by
  intro n hit
  obtain ⟨e,listed,answer⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨first,second,ordered⟩ := mem_pairs.mp listed
  let live : Ports g e := ⟨first,second⟩
  rw [phase_total_count live]
  exact weighted_exact (phase_reports_exact exact (q := (g,e)) live ordered.ne scope true)
    (phase_reports_exact exact (q := (g,e)) live ordered.ne scope false) answer

theorem solve_graph_many_exact {localCount : Counter} (exact : ExactCounter localCount)
    {g : ColourGraph} (scope : Scoped g) {b : Bool} (hit : solveGraphMany localCount g = some b) :
    b = true ↔ ColourApexFold.Colourable g 3 := by
  obtain ⟨e,listed,answer⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨first,second,ordered⟩ := mem_pairs.mp listed
  let live : Ports g e := ⟨first,second⟩
  rw [← colours_positive g,phase_total_count live]
  exact phase_decision_exact (phase_reports_exact exact (q := (g,e)) live ordered.ne scope true)
    (phase_reports_exact exact (q := (g,e)) live ordered.ne scope false) answer

theorem graph_count_from_small_parts (cap : Nat) {g : ColourGraph} {e : Edge}
    (listed : e ∈ pairs g) (small : ∀ r ∈ pieces (g,e), r.length ≤ cap) :
    ∃ n, countGraphMany (boundedCount cap) g = some n := by
  have different := (mem_pairs.mp listed).2.2.ne
  obtain ⟨x,left⟩ := phase_reports_of_small cap (q := (g,e)) different small true
  obtain ⟨y,right⟩ := phase_reports_of_small cap (q := (g,e)) different small false
  cases result : countGraphMany (boundedCount cap) g with
  | none =>
    have missed := List.findSome?_eq_none_iff.mp result e listed
    change weightedTotal (phaseReports (boundedCount cap) (g,e) true,
      phaseReports (boundedCount cap) (g,e) false) = none at missed
    simp [weightedTotal,left,right] at missed
  | some n => exact ⟨n,rfl⟩

theorem graph_solve_from_small_parts (cap : Nat) {g : ColourGraph} {e : Edge}
    (listed : e ∈ pairs g) (small : ∀ r ∈ pieces (g,e), r.length ≤ cap) :
    ∃ b, solveGraphMany (boundedCount cap) g = some b := by
  have different := (mem_pairs.mp listed).2.2.ne
  obtain ⟨x,left⟩ := phase_reports_of_small cap (q := (g,e)) different small true
  obtain ⟨y,right⟩ := phase_reports_of_small cap (q := (g,e)) different small false
  cases result : solveGraphMany (boundedCount cap) g with
  | none =>
    have missed := List.findSome?_eq_none_iff.mp result e listed
    change decidePhases (phaseReports (boundedCount cap) (g,e) true,
      phaseReports (boundedCount cap) (g,e) false) = none at missed
    rw [left,right,decidePhases] at missed
    split at missed
    · contradiction
    · simp at missed
  | some b => exact ⟨b,rfl⟩

def countManyCNF (localCap : Nat) (f : CNF Nat) : Option Nat :=
  (readColourGraph (paritySource f)).bind (countGraphMany (boundedCount localCap))

def solveManyCNF (localCap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraphMany (boundedCount localCap))

theorem count_many_cnf_exact (localCap : Nat) {f : CNF Nat} :
    Agrees (countManyCNF localCap f)
      (surviving (XORSAT.labels (paritySource f).1).toFinset (paritySource f).1 (paritySource f).2).card := by
  intro n hit
  obtain ⟨g,read,answer⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,scope,_,_⟩ := read_colour_checked read
  rw [same]
  exact (count_graph_many_exact (bounded_count_exact localCap) scope answer).trans
    (exact_survival_counts_colourings scope (read_raw_colour_incident read)).symm

theorem solve_many_cnf_exact (localCap : Nat) {f : CNF Nat} {b : Bool}
    (hit : solveManyCNF localCap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,answer⟩ := Option.bind_eq_some_iff.mp hit
  have scope := (read_colour_checked read).2.1
  exact (solve_graph_many_exact (bounded_count_exact localCap) scope answer).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem solve_many_cnf_of_small_parts (cap : Nat) {f : CNF Nat} {g : ColourGraph} {e : Edge}
    (read : readColourGraph (paritySource f) = some g) (listed : e ∈ pairs g)
    (small : ∀ r ∈ pieces (g,e), r.length ≤ cap) : ∃ b, solveManyCNF cap f = some b := by
  unfold solveManyCNF
  rw [read]
  exact graph_solve_from_small_parts cap listed small

theorem two_phase_zeros_decide {a b : List (Option Nat)}
    (sameBlocked : some 0 ∈ a) (differentBlocked : some 0 ∈ b) :
    decidePhases (productReport a,productReport b) = some false := by
  have zero {xs : List (Option Nat)} (found : some 0 ∈ xs) : productReport xs = some 0 := by
    have seen : xs.any (· == some 0) = true :=
      List.any_eq_true.mpr ⟨some 0,found,by decide⟩
    simp only [productReport,seen,ite_true]
  rw [zero sameBlocked,zero differentBlocked]
  rfl

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair
