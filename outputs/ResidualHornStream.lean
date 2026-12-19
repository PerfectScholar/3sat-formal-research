import ResidualHornSublinearBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration

/-! Stream the candidate supports with a binary counter. The counter is
decoded one word at a time, so no list of all supports is materialized. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor.HornBlock.Orientation (checks)
open PositiveDefects.OrientedHorn (prepare extract extractFrom)
open CanonicalResidual.PinSummary.MomentBall (selections selections_exact)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def radix (ns : Names) : Nat := ns.length+1

def digit (ns : Names) (j : Nat) : Names := (ns.map fun v => [v]).getD j []

def decode (ns : Names) : Nat → Nat → Names
  | 0, _ => []
  | r+1, k => digit ns (k % radix ns) ++ decode ns r (k / radix ns)

private theorem digit_inside (ns : Names) {j : Nat} (seen : j < ns.length) :
    digit ns j = [ns[j]] := by
  have loc : j < (ns.map fun v => [v]).length := by simpa using seen
  simp [digit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem loc]

private theorem digit_empty (ns : Names) {j : Nat} (seen : ns.length ≤ j) :
    digit ns j = [] := by
  have loc : (ns.map fun v => [v]).length ≤ j := by simpa using seen
  simp [digit,List.getD_eq_getElem?_getD,List.getElem?_eq_none loc]

private theorem digit_small (ns : Names) (j : Nat) :
    (digit ns j).length ≤ 1 ∧ digit ns j ⊆ ns := by
  by_cases here : j < ns.length
  · rw [digit_inside ns here]
    exact ⟨by simp,fun v hv => (List.mem_singleton.mp hv).symm ▸ List.getElem_mem here⟩
  · simp [digit_empty ns (Nat.le_of_not_gt here)]

theorem decode_sound (ns : Names) (r k : Nat) :
    (decode ns r k).length ≤ r ∧ decode ns r k ⊆ ns := by
  induction r generalizing k with
  | zero => simp [decode]
  | succ r ih =>
    obtain ⟨width,scope⟩ := digit_small ns (k % radix ns)
    obtain ⟨count,inside⟩ := ih (k / radix ns)
    simp only [decode,List.length_append]
    exact ⟨by omega,fun _ h => (List.mem_append.mp h).elim (fun h => scope h) (fun h => inside h)⟩

private theorem prepend_code (ns : Names) (r k j : Nat) (hj : j < radix ns)
    (hk : k < radix ns ^ r) :
    j + radix ns*k < radix ns ^ (r+1) ∧
      decode ns (r+1) (j+radix ns*k) = digit ns j ++ decode ns r k := by
  have positive : 0 < radix ns := Nat.succ_pos _
  constructor
  · have t := Nat.mul_le_mul_left (radix ns) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at t
    rw [pow_succ,Nat.mul_comm (radix ns ^ r)]
    omega
  · rw [decode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt hj,Nat.zero_add]

theorem decode_complete (ns : Names) (r : Nat) {xs : Names}
    (width : xs.length ≤ r) (scope : xs ⊆ ns) :
    ∃ k < radix ns ^ r,decode ns r k = xs := by
  induction r generalizing xs with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero width)
    exact ⟨0,by simp,empty.symm⟩
  | succ r ih =>
    cases xs with
    | nil =>
      obtain ⟨k,hk,value⟩ := ih (xs := []) (by simp) (List.nil_subset _)
      obtain ⟨lt,exact_⟩ := prepend_code ns r k ns.length (Nat.lt_succ_self ns.length) hk
      exact ⟨_,lt,by rw [exact_,digit_empty ns le_rfl,value]; rfl⟩
    | cons v vs =>
      have used := scope List.mem_cons_self
      let j := ns.idxOf v
      have hj : j < ns.length := List.idxOf_lt_length_of_mem used
      obtain ⟨k,hk,value⟩ := ih (by simpa using width) (fun _ h => scope (List.mem_cons_of_mem _ h))
      obtain ⟨lt,exact_⟩ := prepend_code ns r k j (hj.trans (Nat.lt_succ_self _)) hk
      exact ⟨_,lt,by rw [exact_,digit_inside ns hj,List.getElem_idxOf hj,value]; rfl⟩

theorem decode_digits (ns : Names) (r code : Nat) : decode ns r code =
    (List.range r).flatMap (fun j => digit ns (code / radix ns ^ j % radix ns)) := by
  induction r generalizing code with
  | zero => simp [decode]
  | succ r ih =>
    rw [decode,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [pow_zero,Nat.div_one]
    congr 1
    apply List.flatMap_congr
    intro j _
    rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (radix ns)]

namespace Counter

abbrev State (α : Type) := (α × Nat) × Bool

def initial {α : Type} (x : α) : State α := ((x,0),false)

def step {α : Type} (test : α × Nat → Bool) (s : State α) : State α :=
  ((s.1.1,s.1.2+1),s.2 || test s.1)

def search {α : Type} (count : α → Nat) (test : α × Nat → Bool) (x : α) : Bool :=
  ((step test)^[count x] (initial x)).2

theorem iterate_eq {α : Type} (test : α × Nat → Bool) (x : α) (k : Nat) :
    (step test)^[k] (initial x) = ((x,k),(List.range k).any fun j => test (x,j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,step,List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false]

theorem search_exact {α : Type} (count : α → Nat) (test : α × Nat → Bool) (x : α) :
    search count test x = true ↔ ∃ j < count x,test (x,j) = true := by
  simp [search,iterate_eq,List.any_eq_true]

end Counter

def rowCount (p : Mixed) : Nat := p.1.length

def labels (p : Mixed) : Names := XORSAT.labels p.1

def trials (p : Mixed) : Nat := radix (labels p) ^ rowCount p

def checkIndex (x : Mixed × Nat) : Bool :=
  candidate x.1 (decode (labels x.1) (rowCount x.1) x.2)

def solvePrepared (p : Mixed) : Bool := Counter.search trials checkIndex p

theorem solvePrepared_eq (p : Mixed) : solvePrepared p = search (rowCount p) p := by
  apply Bool.eq_iff_iff.mpr
  rw [solvePrepared,Counter.search_exact,search,List.any_eq_true]
  constructor
  · rintro ⟨i,_,good⟩
    obtain ⟨size,scope⟩ := decode_sound (labels p) (rowCount p) i
    exact ⟨_,(selections_exact ..).mpr ⟨size,scope⟩,good⟩
  · rintro ⟨t,listed,good⟩
    obtain ⟨size,scope⟩ := (selections_exact ..).mp listed
    obtain ⟨i,within,identified⟩ := decode_complete (labels p) (rowCount p) size scope
    exact ⟨i,within,by simpa [checkIndex,identified] using good⟩

/-- None is an unrecognized input, some none is an affine refutation,
and some (some q) requests the streamed search on q. -/
abbrev Plan := Option (Option Mixed)

def readyPlan (q : Mixed) : Plan :=
  if TwoSAT.solve (checks q.2) then some (some (paint q (TwoSAT.assignment (checks q.2)))) else none

def planMixed (q : Mixed) : Plan :=
  if XORSAT.solve q.1 then readyPlan (prepare q) else some none

def planRaw (f : CNF Nat) : Plan :=
  let first := planMixed (extract f)
  if first.isSome then first else planMixed (extractFrom f f)

def execute (p : Plan) : Option Bool :=
  match p with
  | none => none
  | some none => some false
  | some (some q) => some (solvePrepared q)

def run (f : CNF Nat) : Option Bool := execute (planRaw f)

def chosenRows (f : CNF Nat) : Nat :=
  match planRaw f with
  | some (some q) => rowCount q
  | _ => 0

def trialCount (p : Plan) : Nat :=
  match p with
  | some (some q) => trials q
  | _ => 0

theorem execute_ready {q : Mixed} {cap : Nat} (enough : q.1.length ≤ cap) :
    execute (readyPlan q) = process cap q := by
  by_cases checked : TwoSAT.solve (checks q.2) = true
  · let p := paint q (TwoSAT.assignment (checks q.2))
    have count : rowCount p = q.1.length := by simp [p,rowCount,paint]
    -- Searching a larger complete radius leaves the verdict unchanged.
    have horn : p.2.IsHorn := Cofactor.HornBlock.Orientation.oriented_horn checked
    have a := search_exact (cap := q.1.length) horn (by simpa [rowCount] using count.le)
    have b := search_exact (cap := cap) horn (by simpa [rowCount] using count.le.trans enough)
    have same : search q.1.length p = search cap p := Bool.eq_iff_iff.mpr (a.trans b.symm)
    have value : solvePrepared p = search cap p := (solvePrepared_eq p).trans (by rw [count,same])
    simpa [readyPlan,process,enough,checked,execute,p] using congrArg some value
  · simp [readyPlan,process,enough,checked,execute]

theorem execute_mixed {q : Mixed} {cap : Nat} (enough : (prepare q).1.length ≤ cap) :
    execute (planMixed q) = runMixed cap q := by
  by_cases live : XORSAT.solve q.1 = true
  · simp [planMixed,runMixed,live,execute_ready enough]
  · simp [planMixed,runMixed,live,execute]

theorem run_eq (f : CNF Nat) {cap : Nat} (primary : (prepare (extract f)).1.length ≤ cap)
    (fallback : (prepare (extractFrom f f)).1.length ≤ cap) :
    run f = runCNF cap f := by
  have first := execute_mixed primary
  have next := execute_mixed fallback
  cases h : planMixed (extract f) with
  | none => simp [run,planRaw,runCNF,h,← first,← next,execute]
  | some plan => cases plan <;> simp [run,planRaw,runCNF,h,← first,execute]

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  let cap := max (prepare (extract f)).1.length (prepare (extractFrom f f)).1.length
  rw [run_eq f (cap := cap) (le_max_left _ _) (le_max_right _ _)] at hit
  exact runCNF_exact hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream
