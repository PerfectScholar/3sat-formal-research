import ResidualPrivateParityProjection

/-! Discover wide private parity rows after projecting all names absent from the ordinary clauses. -/
namespace CanonicalResidual.PhaseJoin.PrivateParity

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)

def invisible (q : Query) : List Nat := (XORSAT.labels q.1).filter fun v => !q.2.distinctVars.contains v

def collapse (q : Query) : Query := (AffineRows.project q.1 (invisible q),q.2)

theorem collapse_exact (q : Query) (a : Assignment) : AffineUnitPropagation.Holds (collapse q) a ↔
    ∃ b : Assignment, AgreesOutside (invisible q) b a ∧ AffineUnitPropagation.Holds q b := by
  have ordinary {b : Assignment} (same : AgreesOutside (invisible q) b a) : q.2.eval b = q.2.eval a := by
    apply CNF.eval_congr
    intro v used
    apply same
    intro hidden
    have on : q.2.distinctVars.contains v = true := List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr used)
    have off : (!q.2.distinctVars.contains v) = true := (List.mem_filter.mp hidden).2
    rw [on] at off
    cases off
  change (AffineRows.project q.1 (invisible q)).Holds a ∧ q.2.eval a = true ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨⟨b,same,rows⟩,plain⟩
    exact ⟨b,same,rows,(ordinary same).trans plain⟩
  · rintro ⟨b,same,rows,plain⟩
    exact ⟨⟨b,same,rows⟩,(ordinary same).symm.trans plain⟩

theorem collapse_sat (q : Query) : AffineClauseVolume.Satisfiable (collapse q) ↔ AffineClauseVolume.Satisfiable q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,model⟩ := (collapse_exact q a).mp ha
    exact ⟨b,model⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(collapse_exact q a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

def eligible (q : Query) : Option Eqn := q.1.find? fun e => check (q,e)

def step (q : Query) : Query := (eligible q).elim q fun e => projectRow (q,e)

theorem step_sat (q : Query) : AffineClauseVolume.Satisfiable (step q) ↔ AffineClauseVolume.Satisfiable q := by
  cases selected : eligible q with
  | none => simp [step,selected]
  | some e =>
    have valid := (check_exact (q,e)).mp (List.find?_some (p := fun e => check (q,e)) selected)
    rw [step,selected,Option.elim_some]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,_,model⟩ := (row_projection valid a).mp ha
      exact ⟨b,model⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(row_projection valid a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

theorem step_rows (q : Query) : (step q).1.Sublist q.1 := by
  cases h : eligible q with
  | none => simp [step,h]
  | some _ => simp [step,h,projectRow,rest]

theorem step_short {q : Query} (changes : step q ≠ q) : (step q).1.length < q.1.length := by
  cases h : eligible q with
  | none => exact (changes (by simp [step,h])).elim
  | some e =>
    have found : e ∈ q.1 := List.mem_of_find?_eq_some h
    simp only [step,h,Option.elim_some,projectRow,rest]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨e,found,by simp⟩

def close (q : Query) : Query := step^[q.1.length] q

private theorem fixed_after (q : Query) (n : Nat) (bound : q.1.length ≤ n) : step (step^[n] q) = step^[n] q := by
  induction n generalizing q with
  | zero =>
    change step q = q
    by_contra no
    have small := step_short no
    omega
  | succ n ih =>
    by_cases same : step q = q
    · rw [Function.iterate_fixed same]
      exact same
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have drop := step_short same; omega)

theorem close_fixed (q : Query) : step (close q) = close q := fixed_after q _ le_rfl

theorem close_sat (q : Query) : AffineClauseVolume.Satisfiable (close q) ↔ AffineClauseVolume.Satisfiable q := by
  have each (n : Nat) : AffineClauseVolume.Satisfiable (step^[n] q) ↔ AffineClauseVolume.Satisfiable q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact each _

def reduce (q : Query) : Query := close (collapse q)

theorem reduce_sat (q : Query) : AffineClauseVolume.Satisfiable (reduce q) ↔ AffineClauseVolume.Satisfiable q :=
  (close_sat (collapse q)).trans (collapse_sat q)

def solve (q : Query) : Option Bool := AffineClauseVolume.solve (reduce q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ AffineClauseVolume.Satisfiable q :=
  (AffineClauseVolume.solve_exact hit).trans (reduce_sat q)

end CanonicalResidual.PhaseJoin.PrivateParity

#print axioms CanonicalResidual.PhaseJoin.PrivateParity.collapse_exact
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.close_fixed
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.reduce_sat
