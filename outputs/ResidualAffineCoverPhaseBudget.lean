import ResidualAffineObservationComponents
import ResidualAffineSignalDependence
import ResidualAffineCoverClosure

/-! Factor on parity signals before allocating any phase enumeration. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget

open Cslib Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (enumList mem_enumList length_enumList)
open AffineRelativeBasis (holds_append)
open AffineObservationRank (coordinates phaseAccepts phase_exact phaseBoard phasePins_exact coordinates_determine)

set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

abbrev Source := AffineCoverLeaf.Query
abbrev Packet := AffineClauseVolume.Query
abbrev Formula := AffineSignalProjection.FreeProjection.Formula

def positive (e : AffineRows.Eqn) : Clause (List Nat) := [(e.vars,e.rhs)]

def excluded (d : XORSAT.System) : Clause (List Nat) :=
  d.map fun e => (e.vars,!e.rhs)

def formula (q : Source) : Formula := q.1.map positive ++ q.2.map excluded

private theorem positive_exact (e : AffineRows.Eqn) (a : Nat → Bool) :
    (positive e).eval (AffineSignalProjection.value a) = true ↔ e.Holds a := by
  simp only [positive,Clause.eval_eq_true_iff,List.mem_singleton,exists_eq_left]
  rfl

private theorem excluded_exact (d : XORSAT.System) (a : Nat → Bool) :
    (excluded d).eval (AffineSignalProjection.value a) = true ↔ ¬ d.Holds a := by
  classical
  rw [Clause.eval_eq_true_iff]
  change (∃ l, l ∈ excluded d ∧ AffineSignalProjection.value a l.1 = l.2) ↔
    ¬ ∀ e ∈ d,e.Holds a
  push Not
  have neq (e : AffineRows.Eqn) : (AffineSignalProjection.value a e.vars = !e.rhs) ↔ ¬ e.Holds a := by
    change (AffineSignalProjection.value a e.vars = !e.rhs) ↔
      AffineSignalProjection.value a e.vars ≠ e.rhs
    cases e.rhs <;> cases AffineSignalProjection.value a e.vars <;> decide
  constructor
  · rintro ⟨l,seen,ok⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp seen
    exact ⟨e,he,(neq e).mp ok⟩
  · rintro ⟨e,he,bad⟩
    exact ⟨(e.vars,!e.rhs),List.mem_map_of_mem he,
      (neq e).mpr bad⟩

theorem formula_exact (q : Source) (a : Nat → Bool) :
    (formula q).eval (AffineSignalProjection.value a) = true ↔ AffineCoverClosure.Holds q a := by
  simp only [formula,CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_map,
    positive_exact,excluded_exact,AffineCoverClosure.Holds,AffineSystem.Holds]

def packets (q : Source) : List Packet :=
  AffineObservationRank.Components.pieces (AffineSignalProjection.Dependence.compile (formula q))

theorem packets_exact (q : Source) :
    AffineCoverLeaf.SAT q ↔ ∀ p ∈ packets q,AffineClauseVolume.Satisfiable p := by
  refine (exists_congr (fun a => (formula_exact q a).symm)).trans ?_
  exact (AffineSignalProjection.Dependence.compile_exact (formula q)).symm.trans
    (AffineObservationRank.Components.pieces_sat _)

def counts (ps : List Packet) : List Nat :=
  ps.map fun p => 2^(coordinates p).length

def demand (ps : List Packet) : Nat := (counts ps).sum

def budget (q : Source) : Nat := (q.1.length + q.2.length + 1)^2

def width (cap : Nat) (xs : List Nat) : Nat :=
  if 2^xs.length ≤ cap then xs.length else 0

def words (cap : Nat) (xs : List Nat) : List (List Bool) := enumList (width cap xs)

def scan (cap : Nat) (p : Packet) : Bool :=
  (words cap (coordinates p)).any (phaseAccepts p (coordinates p))

def solveWith (cap : Nat) (ps : List Packet) : Option Bool :=
  if demand ps ≤ cap then some (ps.all (scan cap)) else none

def run (q : Source) : Option Bool := solveWith (budget q) (packets q)

theorem demand_le_of_mem {p : Packet} {ps : List Packet} (hp : p ∈ ps) :
    2^(coordinates p).length ≤ demand ps := by
  induction ps with
  | nil => simp at hp
  | cons h t ih =>
    simp only [demand,counts,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with eq | rest
    · simp [eq]
    · have bound := ih rest
      change 2^(coordinates p).length ≤ ((counts t).sum) at bound
      exact bound.trans (Nat.le_add_left ..)

theorem words_count {cap : Nat} {xs : List Nat} (fit : 2^xs.length ≤ cap) :
    (words cap xs).length = 2^xs.length := by
  simp [words,width,fit,length_enumList]

theorem total_passes {cap : Nat} {ps : List Packet} (fit : demand ps ≤ cap) :
    (ps.map (fun p => (words cap (coordinates p)).length)).sum = demand ps := by
  congr 1
  apply List.map_congr_left
  intro p hp
  exact words_count ((demand_le_of_mem hp).trans fit)

theorem scan_exact {cap : Nat} {p : Packet} (fit : 2^(coordinates p).length ≤ cap) :
    scan cap p = true ↔ AffineClauseVolume.Satisfiable p := by
  let xs := coordinates p
  have ready : 2^xs.length ≤ cap := fit
  change (words cap xs).any (phaseAccepts p xs) = true ↔ _
  simp only [words,width,ite_eq_left ready,List.any_eq_true,mem_enumList]
  constructor
  · rintro ⟨word,size,yes⟩
    obtain ⟨a,ha,ok⟩ := (phase_exact (coordinates_determine p) size).mp yes
    exact ⟨a,((holds_append ..).mp ha).2,ok⟩
  · rintro ⟨a,ha,ok⟩
    let word := xs.map a
    have size : word.length = xs.length := List.length_map _
    refine ⟨word,size,(phase_exact (coordinates_determine p) size).mpr ?_⟩
    exact ⟨a,(holds_append ..).mpr ⟨(phasePins_exact size a).mpr rfl,ha⟩,ok⟩

theorem solveWith_available (cap : Nat) (ps : List Packet) :
    (solveWith cap ps).isSome = true ↔ demand ps ≤ cap := by
  simp [solveWith]

theorem solveWith_exact {cap : Nat} {ps : List Packet} {b : Bool} (hit : solveWith cap ps = some b) :
    b = true ↔ ∀ p ∈ ps,AffineClauseVolume.Satisfiable p := by
  have fit : demand ps ≤ cap := (solveWith_available ..).mp (by rw [hit]; rfl)
  have same : ps.all (scan cap) = b := by simpa only [solveWith,ite_eq_left fit,Option.some.injEq] using hit
  rw [← same,List.all_eq_true]
  exact forall₂_congr fun p hp => scan_exact ((demand_le_of_mem hp).trans fit)

theorem run_available (q : Source) :
    (run q).isSome = true ↔ demand (packets q) ≤ budget q :=
  solveWith_available ..

theorem run_exact {q : Source} {b : Bool} (hit : run q = some b) :
    b = true ↔ AffineCoverLeaf.SAT q :=
  (solveWith_exact hit).trans (packets_exact q).symm

#print axioms formula_exact
#print axioms packets_exact
#print axioms demand_le_of_mem
#print axioms words_count
#print axioms total_passes
#print axioms scan_exact
#print axioms solveWith_available
#print axioms solveWith_exact
#print axioms run_available
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget
