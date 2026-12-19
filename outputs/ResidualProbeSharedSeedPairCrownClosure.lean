import ResidualProbeSharedSeedPairCrown

/-! Insert the matching-qualified region rule into the existing exact descent. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact)

def simplify (es : Edges) : Option Packet := (Neighborhood.simplify es).orElse (fun _ => extra es)

theorem simplify_valid : ValidRule simplify := by
  intro es q answer
  cases earlier : Neighborhood.simplify es with
  | none => exact extra_rule (by simpa [simplify,earlier] using answer)
  | some r => exact Neighborhood.simplify_valid (by simpa [simplify,earlier] using answer)

theorem simplify_none (es : Edges) : simplify es = none ↔
    Neighborhood.simplify es = none ∧ ∀ v ∈ vertices es,probe es v = none := by
  cases earlier : Neighborhood.simplify es <;> simp [simplify,earlier,extra_none]

def close (es : Edges) : Packet := run simplify es

theorem close_qualified (es : Edges) :
    Neighborhood.simplify (close es).1 = none ∧
    ∀ v ∈ vertices (close es).1,probe (close es).1 v = none :=
  (simplify_none _).mp (run_stops simplify_valid es)

theorem close_exact {es : Edges} {n : Nat} (best : Exact (close es).1 n) :
    Exact es ((close es).2+n) := run_exact simplify_valid best

def minimum (es : Edges) : Option Nat :=
  let q := close es
  if q.2 = 0 then Neighborhood.minimum es else
    ((Star.minimum q.1).map fun n => q.2+n).orElse fun _ => Neighborhood.minimum es

theorem minimum_exact {es : Edges} {n : Nat} (result : minimum es = some n) : Exact es n := by
  by_cases empty : (close es).2 = 0
  · exact Neighborhood.minimum_exact (by simpa [minimum,empty] using result)
  · cases h : Star.minimum (close es).1 with
    | none => exact Neighborhood.minimum_exact (by simpa [minimum,empty,h] using result)
    | some k =>
      have eq : (close es).2+k = n := by simpa [minimum,empty,h] using result
      exact eq ▸ close_exact (Star.minimum_exact h)

theorem minimum_preserves {es : Edges} {n : Nat} (base : Neighborhood.minimum es = some n) :
    minimum es = some n := by
  by_cases empty : (close es).2 = 0
  · simp [minimum,empty,base]
  · cases h : Star.minimum (close es).1 with
    | none => simp [minimum,empty,h,base]
    | some k =>
      have earlier := Neighborhood.minimum_exact base
      have later := close_exact (Star.minimum_exact h)
      obtain ⟨s,_,hs,sz⟩ := earlier.1
      obtain ⟨t,_,ht,tz⟩ := later.1
      have eq : (close es).2+k = n := Nat.le_antisymm (sz ▸ later.2 s hs) (tz ▸ earlier.2 t ht)
      simp [minimum,empty,h,eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let rest := residual rows fixed
  if rows.any List.isEmpty then Neighborhood.within q
  else if pairOnly rest then (minimum (edges rest)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Neighborhood.within_exact q answer
  · split at answer
    · rename_i shape
      cases h : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) with
      | none => simp [h] at answer
      | some n =>
        simp only [h,Option.map_some,Option.some.injEq] at answer
        rw [← answer,decide_eq_true_eq,optimum_grouped (Components.optimum_of_exact shape (minimum_exact h))]
    · contradiction

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (answer : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at answer
  split at answer
  · rename_i eq
    exact (within_exact _ answer).trans
      (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown
