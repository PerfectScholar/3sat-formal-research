import ModThreePairMasksSolve
import ResidualColourPaletteBoundaryGateBackbone
import Mathlib.Algebra.BigOperators.Ring.List

/-! Extract the pair restrictions once. Ground all fixed readings and merge
signed aliases in the affine forms before asking for a 2-SAT reduction. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Contract

open Cslib.Logic.PL Signatures
open CoordinateMasks (active coordinates BooleanSat)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

abbrev Term := F × Backbone.Datum

def core (rows : System) : CNF Nat := rows.flatMap rowsFor

def terms (t : Backbone.Table) (r : Row) : List Term :=
  (active r.coeffs 0).map fun p => (p.1,Backbone.lookup (t,p.2))

def offset (p : Term) : F := p.1 * bit (p.2.1.getD (!p.2.2.2))

def coefficient (j : Nat) (p : Term) : F :=
  if p.2.1.isNone && p.2.2.1 == j then
    if p.2.2.2 then p.1 else -p.1
  else 0

def collapse (n : Nat) (t : Backbone.Table) (r : Row) : Row :=
  let ps := terms t r
  ⟨(List.range n).map fun j => (ps.map (coefficient j)).sum,
    r.rhs - (ps.map offset).sum⟩

def reduce (n : Nat) (rows : System) (o : GuardImplicationTable.Oracle) : System :=
  let t := Backbone.entries (o,List.range n)
  rows.map (collapse n t)

theorem core_width (rows : System) : ∀ c ∈ core rows,c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hc
  exact rowsFor_width r c hr

theorem core_model {n : Nat} {rows : System} {a : Nat → Bool} (width : Width n rows)
    (model : ∀ r ∈ rows,value r (seed n a) ≠ 2) : (core rows).eval a = true := by
  rw [core,CNF.eval_flatMap_eq_true_iff]
  intro r hr
  by_cases small : available r = true
  · exact (rowsFor_eval (width r hr) small a).mpr (model r hr)
  · have empty : rowsFor r = [] := by
      unfold rowsFor
      cases h : active r.coeffs 0 with
      | nil => simp [available,h] at small
      | cons u us =>
        rcases us with _ | ⟨v,_ | ⟨w,ws⟩⟩
        · simp [available,h] at small
        · simp [available,h] at small
        · rfl
    simp [empty]

private theorem choose_bounded (o : GuardImplicationTable.Oracle) {n x : Nat} (fits : x < n) :
    (Backbone.choose ((o,List.range n),x)).2.1 < n := by
  unfold Backbone.choose
  split
  · exact fits
  · split
    · exact fits
    · unfold Backbone.representative
      dsimp only
      cases hit : (List.range n).find? (fun y => Backbone.equivalent o x y) with
      | none => simpa [hit] using fits
      | some y =>
        have used := List.mem_range.mp (List.mem_of_find?_eq_some hit)
        simpa [hit] using used

private theorem lookup_bounded (o : GuardImplicationTable.Oracle) {n x : Nat} (fits : x < n) :
    (Backbone.lookup (Backbone.entries (o,List.range n),x)).2.1 < n := by
  unfold Backbone.lookup
  cases h : (Backbone.entries (o,List.range n)).find? (fun e => e.1 == x) with
  | none => simpa [h] using fits
  | some e =>
    have test := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Backbone.Datum => e.1 == x) h)
    obtain ⟨y,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have named : y = x := (congrArg Prod.fst eq).trans test
    subst y
    simpa only [h,Option.map_some,Option.getD_some,← eq] using choose_bounded o fits

theorem dot_columns {α : Type} (column : Nat → α → F) (js : List Nat) (ps : List α)
    (a : Nat → Bool) :
    dot (js.map fun j => (ps.map (column j)).sum) (js.map (bit ∘ a)) =
      (ps.map fun p => (js.map fun j => column j p * bit (a j)).sum).sum := by
  induction js with
  | nil => simp [dot]
  | cons j js ih =>
    simp only [List.map_cons,dot,Function.comp_apply,ih,List.sum_cons]
    rw [← List.sum_map_mul_right,List.sum_map_add]

theorem one_column (js : List Nat) (a : Nat → Bool) {y : Nat}
    (nd : js.Nodup) (seen : y ∈ js) (c : F) :
    (js.map fun j => (if y == j then c else 0) * bit (a j)).sum = c * bit (a y) := by
  induction js with
  | nil => simp at seen
  | cons j js ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases same : y = j
    · subst j
      have empty : (js.map fun j => (if y == j then c else 0) * bit (a j)) = js.map (fun _ => 0) := by
        apply List.map_congr_left
        intro k hk
        have different : y ≠ k := fun eq => out (eq ▸ hk)
        simp [different]
      simp only [List.map_cons,List.sum_cons,beq_self_eq_true,ite_true,empty]
      simp
    · have used : y ∈ js := (List.mem_cons.mp seen).resolve_left same
      simpa [same] using ih tail used

private theorem bit_flip : ∀ b : Bool,bit (!b) = 1 - bit b := by decide +kernel

private theorem term_value {n : Nat} (a : Nat → Bool) (p : Term) (fits : p.2.2.1 < n) :
    ((List.range n).map fun j => coefficient j p * bit (a j)).sum + offset p =
      p.1 * bit (p.2.1.getD (p.2.2.eval a)) := by
  rcases p with ⟨c,b,⟨y,s⟩⟩
  cases b with
  | some b => simp [coefficient,offset]
  | none =>
    have used : y ∈ List.range n := List.mem_range.mpr fits
    cases s with
    | false =>
      have cols := one_column (List.range n) a List.nodup_range used (-c)
      simp only [coefficient,Option.isNone_none,Bool.true_and,Bool.false_eq_true,ite_false]
      rw [cols]
      have read : Literal.eval a (y,false) = !a y := by cases h : a y <;> simp [Literal.eval,h]
      simp only [offset,Option.getD_none,Bool.not_false,read,bit_flip]
      have one : bit true = 1 := rfl
      rw [one]
      ring
    | true =>
      have read : Literal.eval a (y,true) = a y := by cases h : a y <;> simp [Literal.eval,h]
      simpa [coefficient,offset,read,bit] using
        one_column (List.range n) a List.nodup_range used c

theorem collapse_value {n : Nat} (o : GuardImplicationTable.Oracle) (a : Nat → Bool)
    {r : Row} (width : r.coeffs.length = n) :
    let t := Backbone.entries (o,List.range n)
    value (collapse n t r) (seed n a) = value r (seed n (Backbone.restore t a)) := by
  dsimp only
  let t := Backbone.entries (o,List.range n)
  change value (collapse n t r) (seed n a) = value r (seed n (Backbone.restore t a))
  rw [CoordinateMasks.value_active r]
  unfold value collapse seed
  dsimp only
  rw [dot_columns coefficient]
  let ps := terms t r
  have sum_split :
      ((ps.map fun p => ((List.range n).map fun j => coefficient j p * bit (a j)).sum).sum
        + (ps.map offset).sum) =
      (ps.map fun p => p.1 * bit (p.2.1.getD (p.2.2.eval a))).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact term_value a _ (lookup_bounded o (active_lt width hv))
  have read :
      (ps.map fun p => p.1 * bit (p.2.1.getD (p.2.2.eval a))).sum =
      ((active r.coeffs 0).map (fun p => p.1 * ((List.range n).map
        (bit ∘ Backbone.restore t a)).getD p.2 0)).sum := by
    simp only [ps,terms,List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro q hq
    rw [show ((List.range n).map (bit ∘ Backbone.restore t a)).getD q.2 0 =
      bit (Backbone.restore t a q.2) from bit_at _ (active_lt width hq)]
    rfl
  rw [← read,← sum_split]
  ring

theorem reduce_width (n : Nat) (rows : System) (o : GuardImplicationTable.Oracle) :
    Width n (reduce n rows o) := by
  intro r used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  simp [collapse]

theorem reduce_exact {n : Nat} {rows : System} (width : Width n rows) :
    (∃ a : Nat → Bool,∀ r ∈ reduce n rows (GuardImplicationTable.build (core rows)),
      value r (seed n a) ≠ 2) ↔
    ∃ a : Nat → Bool,∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  let o := GuardImplicationTable.build (core rows)
  let t := Backbone.entries (o,List.range n)
  constructor
  · rintro ⟨a,h⟩
    refine ⟨Backbone.restore t a,fun r hr => ?_⟩
    rw [← collapse_value o a (width r hr)]
    exact h _ (List.mem_map_of_mem hr)
  · rintro ⟨a,h⟩
    refine ⟨a,fun r hr => ?_⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have same : Backbone.restore t a = a :=
      Backbone.restore_model (core_width rows) (List.range n) (core_model width h)
    rw [collapse_value o a (width p hp),same]
    exact h p hp

def fallback (n : Nat) (rows : System) : Option Bool :=
  let o := GuardImplicationTable.build (core rows)
  if o.1 then some false else PairMasks.verdict (reduce n rows o)

def verdict (n : Nat) (rows : System) : Option Bool :=
  (PairMasks.verdict rows).orElse fun _ => fallback n rows

theorem fallback_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool}
    (hit : fallback n rows = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  unfold fallback at hit
  dsimp only at hit
  split at hit
  · rename_i conflict
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true fun ⟨a,h⟩ =>
      (GuardImplicationTable.conflict_exact (core_width rows)).mp conflict ⟨a,core_model width h⟩
  · exact (PairMasks.verdict_exact
      (reduce_width n rows (GuardImplicationTable.build (core rows))) hit).trans (reduce_exact width)

theorem verdict_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool}
    (hit : verdict n rows = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases old : PairMasks.verdict rows with
  | none => exact fallback_exact width (by simpa [old] using hit)
  | some c =>
    have same : c = b := by simpa [old] using hit
    exact PairMasks.verdict_exact width (same ▸ old)

def solve (q : Input) : Option Bool :=
  if checks q then (prepare q).elim (some false) (fun ps => verdict q.width (coordinates q.width ps))
  else none

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ BooleanSat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    have width : Width q.width q.rows := by
      simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using checked
    rw [prepare_exact q width] at hit
    by_cases live : ModThreeDense.decide q = true
    · have yes := ((decide_exact q).mp live).2
      have step : verdict q.width (coordinates q.width (trace q.width q.rows)) = some b := by
        simpa only [ite_eq_left live,Option.elim_some] using hit
      exact (verdict_exact (coordinate_width q.width q.rows) step).trans (boolean_coordinates_exact width yes)
    · have old : PairMasks.solve q = some b := by
        simpa [PairMasks.solve,checked,prepare_exact q width,live] using hit
      exact PairMasks.solve_exact old
  · simp at hit

theorem solve_retains {q : Input} {b : Bool} (old : PairMasks.solve q = some b) :
    solve q = some b := by
  by_cases checked : checks q = true
  · cases ready : prepare q with
    | none => simpa [PairMasks.solve,solve,checked,ready] using old
    | some ps =>
      have prior : PairMasks.verdict (coordinates q.width ps) = some b := by
        simpa [PairMasks.solve,checked,ready] using old
      simp [solve,checked,ready,verdict,prior]
  · simp [PairMasks.solve,checked] at old

end CanonicalResidual.ModThreeDense.PairMasks.Contract
