import ResidualMonotoneSelectorAffineInterface

/-! Gaussian elimination cannot introduce a crossing of a support cut.
A pivot and its targets share the pivot name, hence lie on the same side. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def OneSide (area row : Names) : Prop := row ⊆ area ∨ ∀ n ∈ row,n ∉ area

def NoCrossing (area : Names) (rows : Equations) : Prop := ∀ e ∈ rows,OneSide area e.vars

private theorem coefficient_absent {xs : Names} {v : Nat} (absent : v ∉ xs) :
    XORSAT.coefficient xs v = false := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have ne : n ≠ v := fun h => absent (h ▸ List.mem_cons_self)
    have tail : v ∉ ns := fun h => absent (List.mem_cons_of_mem _ h)
    change decide (n = v) + XORSAT.coefficient ns v = false
    rw [decide_eq_false ne,ih tail]
    rfl

private theorem canonical_from {ns : Names} {e : Eqn} {v : Nat}
    (used : v ∈ (AffineRows.canonical ns e).vars) : v ∈ e.vars := by
  by_contra absent
  have hit := (List.mem_filter.mp used).2
  rw [coefficient_absent absent] at hit
  contradiction

private theorem sum_from {ns : Names} {e p : Eqn} {v : Nat}
    (used : v ∈ (AffineRows.plus ns e p).vars) : v ∈ e.vars ∨ v ∈ p.vars := by
  by_contra! absent
  have hit := (List.mem_filter.mp used).2
  rw [coefficient_absent absent.1,coefficient_absent absent.2] at hit
  contradiction

private theorem normalize_cut {area ns : Names} {rows : Equations} (safe : NoCrossing area rows) :
    NoCrossing area (AffineRows.normalize ns rows) := by
  intro e used
  obtain ⟨q,present,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp used)).1
  rcases safe q present with left | right
  · exact .inl (fun _ mem => left (canonical_from mem))
  · exact .inr (fun n mem => right n (canonical_from mem))

private theorem clear_cut {area ns : Names} {v : Nat} {p q : Eqn}
    (pivot : v ∈ p.vars) (safeP : OneSide area p.vars) (safeQ : OneSide area q.vars) :
    OneSide area (AffineRows.clear ns v p q).vars := by
  unfold AffineRows.clear
  split
  · rename_i on
    have together := List.contains_iff_mem.mp on
    rcases safeP with leftP | rightP <;> rcases safeQ with leftQ | rightQ
    · exact .inl (fun _ mem => (sum_from mem).elim (fun used => leftQ used) (fun used => leftP used))
    · exact (rightQ v together (leftP pivot)).elim
    · exact (rightP v pivot (leftQ together)).elim
    · exact .inr (fun n mem => (sum_from mem).elim (rightQ n) (rightP n))
  · exact safeQ

private theorem step_cut {area ns : Names} {rows : Equations} (safe : NoCrossing area rows) (v : Nat) :
    NoCrossing area (AffineRows.step ns v rows) := by
  cases hit : rows.find? (fun e => e.vars.contains v) with
  | none => simpa only [AffineRows.step,hit,Option.elim_none] using safe
  | some p =>
    intro row used
    rw [AffineRows.step,hit,Option.elim_some] at used
    obtain ⟨e,member,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp used)).1
    exact clear_cut
      (List.contains_iff_mem.mp (List.find?_some (p := fun e : Eqn => e.vars.contains v) hit))
      (safe p (List.mem_of_find?_eq_some hit)) (safe e member)

theorem project_no_crossing {area : Names} {rows : Equations} (safe : NoCrossing area rows)
    (hidden : Names) : NoCrossing area (AffineRows.project rows hidden) := by
  have all {ns : Names} {f : Equations} (clean : NoCrossing area f) :
      NoCrossing area (AffineRows.run ns f hidden) := by
    induction hidden generalizing f with
    | nil => exact clean
    | cons v tail ih => exact ih (step_cut clean v)
  exact all (normalize_cut safe)

theorem trim_preserves_cut {c : Closed} {area : Names}
    (safe : ClosedUnder (supports c) area) (kept : Names) :
    ClosedUnder (supports (trim c kept)) area := by
  have clean : NoCrossing area c.1 := by
    intro e used
    by_cases touch : ∃ n ∈ e.vars,n ∈ area
    · have named : e.vars ∈ supports c := List.mem_append_left _
        (List.mem_map.mpr ⟨e,used,rfl⟩)
      exact .inl (safe e.vars named touch)
    · exact .inr (fun n used on => touch ⟨n,used,on⟩)
  intro row used touched
  rcases List.mem_append.mp used with affine | clauses
  · obtain ⟨e,member,rfl⟩ := List.mem_map.mp affine
    have after := project_no_crossing clean (hiddenLabels c.1 kept) e member
    rcases after with left | right
    · exact left
    · obtain ⟨n,here,on⟩ := touched
      exact (right n here on).elim
  · exact safe row (List.mem_append_right _ clauses) touched

theorem observed_boundary_shrinks (p : Plan) (c : Closed) :
    reachable (observe p c) (deltaSeeds p) ⊆ reachable c (deltaSeeds p) := by
  exact reachable_least (reachable_contains c (deltaSeeds p))
    (trim_preserves_cut (reachable_closed c (deltaSeeds p)) (visible p c))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
