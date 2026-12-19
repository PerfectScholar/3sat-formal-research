import ResidualSeparator
import ResidualEliminationSearch

/-! Bounded local projection selected by the primal incidence graph,
with the existing certified elimination search as a complete fallback. -/
namespace CanonicalResidual.Separator

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

def grow (f : Key) (fence seen : Finset Nat) : Finset Nat :=
  seen ∪ (vars (touched f seen) \ fence)

def component (f : Key) (fence : Finset Nat) (seed : Nat) : Finset Nat :=
  (grow f fence)^[ (vars f).card ] {(seed)}

private theorem grow_keeps {f : Key} {fence seen : Finset Nat} : seen ⊆ grow f fence seen :=
  Finset.subset_union_left

private theorem grow_allowed {f : Key} {fence seen : Finset Nat}
    (sub : seen ⊆ vars f \ fence) : grow f fence seen ⊆ vars f \ fence := by
  intro v present
  rcases Finset.mem_union.mp present with prior | next
  · exact sub prior
  · obtain ⟨used, away⟩ := Finset.mem_sdiff.mp next
    obtain ⟨r, hr, s, lit⟩ := mem_vars.mp used
    exact Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨r, (mem_touched.mp hr).1,s,lit⟩, away⟩

private theorem grow_stays {f : Key} {fence seen : Finset Nat}
    (stable : grow f fence seen = seen) (fuel : Nat) :
    (grow f fence)^[fuel] seen = seen := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [Function.iterate_succ_apply, stable] using ih

private theorem growth_stabilizes (f : Key) (fence : Finset Nat) (fuel : Nat) (seen : Finset Nat)
    (sub : seen ⊆ vars f \ fence) (enough : (vars f \ fence).card ≤ fuel + seen.card) :
    let out := (grow f fence)^[fuel] seen
    grow f fence out = out := by
  induction fuel generalizing seen with
  | zero =>
    change grow f fence seen = seen
    symm
    apply Finset.eq_of_subset_of_card_le grow_keeps
    exact (Finset.card_le_card (grow_allowed sub)).trans (by simpa using enough)
  | succ fuel ih =>
    by_cases stable : grow f fence seen = seen
    · have eq := grow_stays stable (fuel+1)
      dsimp only
      rw [eq]
      exact stable
    · have rises := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grow_keeps, Ne.symm stable⟩)
      simp only [Function.iterate_succ_apply]
      exact ih _ (grow_allowed sub) (by omega)

private theorem grow_inside {f : Key} {fence seen inside : Finset Nat}
    (closed : IsBoundary f fence inside) (included : seen ⊆ inside) : grow f fence seen ⊆ inside := by
  intro v hv
  rcases Finset.mem_union.mp hv with old | next
  · exact included old
  · obtain ⟨active, away⟩ := Finset.mem_sdiff.mp next
    obtain ⟨r, hr, s, lit⟩ := mem_vars.mp active
    obtain ⟨present, start, hs, usingSeen⟩ := mem_touched.mp hr
    exact extend_inside closed present hs lit (included usingSeen) away

theorem component_least {f : Key} {fence inside : Finset Nat} {seed : Nat}
    (closed : IsBoundary f fence inside) (start : seed ∈ inside) :
    component f fence seed ⊆ inside := by
  unfold component
  suffices ∀ fuel seen, seen ⊆ inside → (grow f fence)^[fuel] seen ⊆ inside by
    exact this _ _ (Finset.singleton_subset_iff.mpr start)
  intro fuel
  induction fuel with
  | zero => exact fun _ sub => sub
  | succ fuel ih =>
    intro seen sub
    simpa only [Function.iterate_succ_apply] using ih _ (grow_inside closed sub)

theorem component_closed {f : Key} {fence : Finset Nat} {seed : Nat}
    (start : seed ∈ vars f \ fence) : IsBoundary f fence (component f fence seed) := by
  have stable : grow f fence (component f fence seed) = component f fence seed :=
    growth_stabilizes f fence (vars f).card {seed} (Finset.singleton_subset_iff.mpr start)
      ((Finset.card_le_card (Finset.sdiff_subset : vars f \ fence ⊆ vars f)).trans (Nat.le_add_right ..))
  intro v used
  by_cases onFence : v ∈ fence
  · exact Finset.mem_union_right _ onFence
  · have reached : v ∈ grow f fence (component f fence seed) :=
      Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨used,onFence⟩)
    exact Finset.mem_union_left _ (stable ▸ reached)

theorem component_seed (f : Key) (fence : Finset Nat) (seed : Nat) :
    seed ∈ component f fence seed := by
  unfold component
  suffices ∀ fuel seen, seen ⊆ (grow f fence)^[fuel] seen by
    exact this _ _ (Finset.mem_singleton_self _)
  intro fuel
  induction fuel with
  | zero => exact fun _ => Finset.Subset.refl _
  | succ fuel ih =>
    intro seen
    simpa only [Function.iterate_succ_apply] using grow_keeps.trans (ih (grow f fence seen))

def cutCandidates (f : Key) : List (Finset Nat × Finset Nat) :=
  let names := (vars f).sort (· ≤ ·)
  (∅ :: names.map (fun v => {v})).flatMap fun fence =>
    names.map fun v => (fence, component f fence v)

theorem cutCandidates_length (f : Key) :
    (cutCandidates f).length = ((vars f).card + 1) * (vars f).card := by
  simp only [cutCandidates, List.length_flatMap, List.length_map]
  rw [List.map_const', List.sum_replicate_nat]
  simp

theorem cutCandidates_fence {f : Key} {p : Finset Nat × Finset Nat}
    (present : p ∈ cutCandidates f) : p.1.card ≤ 1 := by
  unfold cutCandidates at present
  obtain ⟨fence, listed, interior⟩ := List.mem_flatMap.mp present
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp interior
  rcases List.mem_cons.mp listed with empty | point
  · simp [empty]
  · obtain ⟨name, member, rfl⟩ := List.mem_map.mp point
    simp

def firstCut (cap : Nat) (f : Key) : Option (Finset Nat × Finset Nat) :=
  (cutCandidates f).find? fun p => cutCheck cap f p.1 p.2

theorem firstCut_spec {cap : Nat} {f : Key} {p : Finset Nat × Finset Nat}
    (found : firstCut cap f = some p) : cutCheck cap f p.1 p.2 = true := by
  unfold firstCut at found
  exact List.find?_some (p := fun q : Finset Nat × Finset Nat => cutCheck cap f q.1 q.2) found

theorem firstCut_none_of_checks {cap : Nat} {f : Key}
    (failed : ∀ fence inside, fence.card ≤ 1 → cutCheck cap f fence inside = false) :
    firstCut cap f = none := by
  apply List.find?_eq_none.mpr
  intro p present
  simp [failed p.1 p.2 (cutCandidates_fence present)]

theorem firstCut_complete {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (fenceActive : fence ⊆ vars f) (fenceSmall : fence.card ≤ 1)
    (checked : cutCheck cap f fence inside = true) : ∃ p, firstCut cap f = some p := by
  obtain ⟨⟨seed, hseed⟩, insideActive, disjoint, limit, closed, compatible⟩ := cutCheck_iff.mp checked
  have seedAllowed : seed ∈ vars f \ fence := Finset.mem_sdiff.mpr
    ⟨insideActive hseed, fun h => Finset.disjoint_left.mp disjoint hseed h⟩
  let c := component f fence seed
  have less : c ⊆ inside := component_least closed hseed
  have cClosed : IsBoundary f fence c := component_closed seedAllowed
  have good : cutCheck cap f fence c = true := cutCheck_iff.mpr
    ⟨⟨seed,component_seed f fence seed⟩, less.trans insideActive,
      Finset.disjoint_of_subset_left less disjoint, (Finset.card_le_card less).trans limit,
      cClosed, compatible_of_closed_subset less disjoint cClosed compatible⟩
  have listed : (fence,c) ∈ cutCandidates f := by
    unfold cutCandidates
    apply List.mem_flatMap.mpr
    refine ⟨fence, ?_, List.mem_map.mpr ⟨seed, (Finset.mem_sort _).mpr (insideActive hseed), rfl⟩⟩
    by_cases empty : fence.card = 0
    · obtain rfl := Finset.card_eq_zero.mp empty
      exact List.mem_cons_self
    · have one : fence.card = 1 := by omega
      obtain ⟨name, rfl⟩ := Finset.card_eq_one.mp one
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨name, (Finset.mem_sort _).mpr (fenceActive (Finset.mem_singleton_self _)), rfl⟩)
  cases found : firstCut cap f with
  | none =>
    unfold firstCut at found
    have no := List.find?_eq_none.mp found (fence,c) listed
    simp [good] at no
  | some p => exact ⟨p, rfl⟩

def runCuts (cap : Nat) : Nat → Key → Key
  | 0, f => f
  | fuel + 1, f =>
    match firstCut cap f with
    | none => f
    | some p => runCuts cap fuel (outside f p.2)

theorem runCuts_sat (cap fuel : Nat) (f : Key) : Sat (runCuts cap fuel f) ↔ Sat f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases found : firstCut cap f with
    | none => simp only [runCuts, found]
    | some p =>
      simpa only [runCuts, found] using
        (ih (outside f p.2)).trans (cut_sat (firstCut_spec found))

theorem runCuts_fixed (cap fuel : Nat) (f : Key) (enough : (vars f).card ≤ fuel) :
    firstCut cap (runCuts cap fuel f) = none := by
  induction fuel generalizing f with
  | zero =>
    cases found : firstCut cap f with
    | none => exact found
    | some p =>
      have decrease := cut_decreases (firstCut_spec found)
      omega
  | succ fuel ih =>
    cases found : firstCut cap f with
    | none => simp only [runCuts, found]
    | some p =>
      have decrease := cut_decreases (firstCut_spec found)
      simpa only [runCuts, found] using ih (outside f p.2) (by omega)

def decideWithCuts (cap : Nat) (f : CNF Nat) : Bool :=
  (f.all fun c => decide (c.length ≤ 3)) &&
    solveWithElimination (runCuts cap (vars (encode f)).card (encode f))

theorem decideWithCuts_correct (cap : Nat) (f : CNF Nat) :
    decideWithCuts cap f = true ↔ f ∈ ThreeSAT := by
  change decideWithCuts cap f = true ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  simp [decideWithCuts, Bool.and_eq_true, List.all_eq_true,
    solveWithElimination_correct, runCuts_sat, sat_encode]

end CanonicalResidual.Separator

#print axioms CanonicalResidual.Separator.cutCandidates_length
#print axioms CanonicalResidual.Separator.component_closed
#print axioms CanonicalResidual.Separator.component_least
#print axioms CanonicalResidual.Separator.firstCut_complete
#print axioms CanonicalResidual.Separator.runCuts_fixed
#print axioms CanonicalResidual.Separator.decideWithCuts_correct
