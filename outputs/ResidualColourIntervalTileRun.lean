import ResidualColourIntervalTileSearch

namespace CanonicalResidual.ColourApexFold.IntervalTile

theorem at_start_boundary {g : Graph} {s : Nat} {p : Ports} (found : atStart g s = some p) :
    (ends p).Perm (boundary g (region g s)) := by
  dsimp only [atStart] at found
  split at found
  · exact orientations_sound (List.mem_of_find?_eq_some found)
  · contradiction

theorem locate_boundary {g : Graph} {s : Nat} {p : Ports} (found : locate g = some (s,p)) :
    (ends p).Perm (boundary g (region g s)) := by
  unfold locate at found
  cases h : atStart g (greatest g) with
  | none => simp [h] at found
  | some v =>
    have eq : (greatest g,v) = (s,p) := by simpa only [h,Option.map_some,Option.some.injEq] using found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact at_start_boundary h

theorem step_names (g : Graph) : (step g).1.Sublist g.1 := by
  cases h : locate g with
  | none => simp [step,h]
  | some p =>
    rw [step,h,Option.elim,output_names]
    exact List.filter_sublist

theorem step_within {base current : Graph} (inside : PairQuotient.Within base (some current)) :
    PairQuotient.Within base (some (step current)) := by
  intro t created
  obtain rfl := Option.some.inj created
  have old := inside current rfl
  cases found : locate current with
  | none => simpa [step,found] using old
  | some p =>
    have nodes := (step_names current).trans old.1
    have edges : (step current).2.Sublist (PairQuotient.pool (step current).1) := by
      rw [step,found,Option.elim,output]
      exact PairQuotient.normalize_edges _
    exact ⟨nodes,edges.trans (PairQuotient.pool_sublist nodes)⟩

theorem step_same_iff (g : Graph) : step g = g ↔ locate g = none := by
  constructor
  · intro same
    by_contra available
    have strict := step_strict available
    rw [same] at strict
    exact (Nat.lt_irrefl _ strict)
  · intro none
    simp [step,none]

private theorem stable_after (n : Nat) (g : Graph) (budget : g.1.length < n) :
    step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero => exact (Nat.not_lt_zero _ budget).elim
  | succ n ih =>
    by_cases same : step g = g
    · rw [Function.iterate_fixed same,same]
    · rw [Function.iterate_succ_apply]
      apply ih
      have drop := step_strict (fun none => same ((step_same_iff g).mpr none))
      omega

def fuel (g : Graph) : Nat := g.1.length+1

def run (g : Graph) : Graph := step^[fuel g] (PairQuotient.normalize g)

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 := by
  have same (n : Nat) : Colourable (step^[n] (PairQuotient.normalize g)) 3 ↔ Colourable (PairQuotient.normalize g) 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_exact _).trans ih
  exact (same _).trans (PairQuotient.normalize_exact g 3)

theorem run_fixed (g : Graph) : step (run g) = run g := stable_after _ _ (Nat.lt_succ_self _)

end CanonicalResidual.ColourApexFold.IntervalTile
