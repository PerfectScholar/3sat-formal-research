import ResidualColourDominatedPorts
import ResidualColourTilePartialScan

namespace CanonicalResidual.ColourApexFold.DominatedPorts

open TwoPortProjection (Proposal Enclosed)
open TwoPortProjection.Discovery (Cut Region frame component mem_available mem_component)

def atCut (q : Cut) : Option Region :=
  ((TilePartialScan.parts (frame q)).find? fun r => eligible (q.1,q.2,r)).map (q.2,·)

def locate (g : Graph) : Option Region :=
  (TileScan.orderedCuts g).findSome? fun e => atCut (g,e)

theorem locate_sound {g : Graph} {r : Region} (hit : locate g = some r) :
    eligible (g,r) = true := by
  obtain ⟨e,_,test⟩ := List.exists_of_findSome?_eq_some hit
  change ((TilePartialScan.parts (frame (g,e))).find? fun r => eligible (g,e,r)).map (e,·) = some r at test
  cases picked : (TilePartialScan.parts (frame (g,e))).find? (fun r => eligible (g,e,r)) with
  | none => simp [picked] at test
  | some body =>
    have matchRegion : (e,body) = r := Option.some.inj (by simpa only [picked,Option.map_some] using test)
    have accepted := List.find?_some (p := fun r => eligible (g,e,r)) picked
    exact matchRegion ▸ accepted

theorem locate_complete {g : Graph} {e : Edge} {r : List Nat}
    (can : eligible (g,e,r) = true) : locate g ≠ none := by
  obtain ⟨used,closed,covered⟩ := (eligible_exact (g,e,r)).mp can
  obtain ⟨seed,present⟩ := List.exists_mem_of_ne_nil _ used
  have live : seed ∈ (frame (g,e)).1 := mem_available.mpr
    ⟨closed.contained present,fun eq => closed.primaryOutside (eq ▸ present),
      fun eq => closed.secondaryOutside (eq ▸ present)⟩
  let piece := component (frame (g,e),seed)
  have part : piece ∈ TilePartialScan.parts (frame (g,e)) := TilePartialScan.component_listed live
  have seedIn : seed ∈ piece := mem_component.mpr ⟨live,.refl⟩
  have sub : piece ⊆ r := TwoPortProjection.Discovery.component_in_enclosure (q := (g,e)) closed present
  have valid : eligible (g,e,piece) = true := (eligible_exact _).mpr
    ⟨List.ne_nil_of_mem seedIn,TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := seed)
      closed.primary closed.secondary closed.distinct,fun v h => covered v (sub h)⟩
  have portPair : e ∈ TileScan.orderedCuts g :=
    TileScan.orderedCuts_complete closed.primary closed.secondary closed.distinct
  intro noneFound
  have excluded := List.findSome?_eq_none_iff.mp noneFound e portPair
  unfold atCut at excluded
  cases searched : (TilePartialScan.parts (frame (g,e))).find? (fun s => eligible (g,e,s)) with
  | none => exact (List.find?_eq_none.mp searched piece part) valid
  | some s => simp [searched] at excluded

def step (g : Graph) : Option Graph :=
  if badNeighbourhood g then none
  else match locate g with
  | none => some g
  | some r => (project (g,r)).getD (some g)

private theorem located_project {g : Graph} {r : Region} (found : locate g = some r) :
    project (g,r) = some
      (TwoPortProjection.rewrite g r.1 r.2 (phaseCheck ((g,r),true)) (phaseCheck ((g,r),false))) := by
  rw [project_eq,ite_eq_left (locate_sound found)]

theorem step_exact (g : Graph) : PairQuotient.Feasible (step g) ↔ Colourable g 3 := by
  by_cases bad : badNeighbourhood g = true
  · simp only [step,ite_eq_left bad,PairQuotient.Feasible,Option.elim_none,false_iff]
    exact bad_neighbourhood_sound bad
  · cases found : locate g with
    | none => simp only [step,ite_eq_right bad,found,PairQuotient.Feasible,Option.elim_some]
    | some r =>
      simpa only [step,ite_eq_right bad,found,located_project found,Option.getD_some]
        using project_exact (located_project found)

private theorem rewrite_shape {g : Graph} {r : Region} {t : Graph} {same different : Bool}
    (enclosed : Enclosed g r.1 r.2) (nonempty : r.2 ≠ [])
    (hit : TwoPortProjection.rewrite g r.1 r.2 same different = some t) :
    t.1.Sublist g.1 ∧ t.2.Sublist (PairQuotient.pool t.1) ∧ t.1.length < g.1.length := by
  have strict : (TwoPortProjection.exterior g r.2).1.length < g.1.length := by
    obtain ⟨x,present⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.length_filter_lt_length_iff_exists.mpr ⟨x,enclosed.contained present,by simpa using present⟩
  cases same <;> cases different <;> simp [TwoPortProjection.rewrite] at hit
  · subst t
    exact ⟨List.filter_sublist,PairQuotient.normalize_edges _,strict⟩
  · subst t
    exact ⟨List.filter_sublist.trans List.filter_sublist,PairQuotient.normalize_edges _,
      (List.length_filter_le ..).trans_lt strict⟩
  · subst t
    exact ⟨List.filter_sublist,PairQuotient.normalize_edges _,strict⟩

theorem step_progress {g t : Graph} (hit : step g = some t) :
    t = g ∨ (t.1.Sublist g.1 ∧ t.2.Sublist (PairQuotient.pool t.1) ∧ t.1.length < g.1.length) := by
  unfold step at hit
  split at hit
  · contradiction
  · cases found : locate g with
    | none => exact .inl (by simpa [found,eq_comm] using hit)
    | some r =>
      have ⟨nonempty,closed,_⟩ := (eligible_exact (g,r)).mp (locate_sound found)
      have reduced : TwoPortProjection.rewrite g r.1 r.2
          (phaseCheck ((g,r),true)) (phaseCheck ((g,r),false)) = some t := by
        simpa only [found,located_project found,Option.getD_some] using hit
      exact .inr (rewrite_shape closed nonempty reduced)

theorem step_fixed_iff (g : Graph) :
    step g = some g ↔ badNeighbourhood g = false ∧ locate g = none := by
  by_cases bad : badNeighbourhood g = true
  · simp [step,bad]
  · cases found : locate g with
    | none => simp [step,bad,found]
    | some r =>
      constructor
      · intro same
        have ⟨nonempty,closed,_⟩ := (eligible_exact (g,r)).mp (locate_sound found)
        have hit : TwoPortProjection.rewrite g r.1 r.2
            (phaseCheck ((g,r),true)) (phaseCheck ((g,r),false)) = some g := by
          simpa only [step,ite_eq_right bad,found,located_project found,Option.getD_some] using same
        exact ((Nat.lt_irrefl _) (rewrite_shape closed nonempty hit).2.2).elim
      · rintro ⟨_,absent⟩
        contradiction

def advance (s : Option Graph) : Option Graph := s.bind step

theorem advance_exact (s : Option Graph) : PairQuotient.Feasible (advance s) ↔ PairQuotient.Feasible s := by
  cases s with
  | none => rfl
  | some g => exact step_exact g

theorem advance_within {base : Graph} {s : Option Graph} (bound : PairQuotient.Within base s) :
    PairQuotient.Within base (advance s) := by
  intro t hit
  cases s with
  | none => contradiction
  | some g =>
    obtain ⟨nodes,edges⟩ := bound g rfl
    rcases step_progress (show step g = some t from hit) with rfl | ⟨subset,pool,_⟩
    · exact ⟨nodes,edges⟩
    · have kept := subset.trans nodes
      exact ⟨kept,pool.trans (PairQuotient.pool_sublist kept)⟩

private theorem stable {n : Nat} {s : Option Graph} (budget : ∀ g,s = some g → g.1.length < n) :
    advance (advance^[n] s) = advance^[n] s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (budget g rfl)).elim
  | succ n ih =>
    by_cases fixed : advance s = s
    · rw [Function.iterate_fixed fixed,fixed]
    · rw [Function.iterate_succ_apply]
      apply ih
      intro t hit
      cases s with
      | none => contradiction
      | some g =>
        rcases step_progress (show step g = some t from hit) with same | ⟨_,_,smaller⟩
        · exact (fixed (hit.trans (congrArg some same))).elim
        · have before := budget g rfl
          omega

def run (g : Graph) : Option Graph := advance^[g.1.length+1] (some (PairQuotient.normalize g))

theorem run_exact (g : Graph) : PairQuotient.Feasible (run g) ↔ Colourable g 3 := by
  have preserve (n : Nat) (s : Option Graph) :
      PairQuotient.Feasible (advance^[n] s) ↔ PairQuotient.Feasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_exact _).trans ih
  exact (preserve _ _).trans (PairQuotient.normalize_exact _ 3)

theorem run_fixed (g : Graph) : advance (run g) = run g := by
  apply stable
  intro t loaded
  have eq := Option.some.inj loaded
  subst t
  exact Nat.lt_succ_self _

theorem run_exhausts {g t : Graph} (out : run g = some t) :
    badNeighbourhood t = false ∧ ∀ e r,eligible (t,e,r) = false := by
  have fixed := run_fixed g
  rw [out] at fixed
  have state := (step_fixed_iff t).mp fixed
  exact ⟨state.1,fun e r => Bool.eq_false_iff.mpr (fun good => locate_complete good state.2)⟩

end CanonicalResidual.ColourApexFold.DominatedPorts
