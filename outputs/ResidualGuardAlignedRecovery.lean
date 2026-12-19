import ResidualGuardCanonical
import ResidualGuardSignedStructure

/-! Exactly two names can lack crossing observations on the earlier blocked images. -/
namespace CanonicalResidual.GuardAlignment

open Cslib.Logic.PL DistinctSupports ScopePadding
open SignedIncidence
open SignedPropagationSubstitution (signedValue)
open AutarkyProfile.UniqueBlocks

private theorem boost_member {f : CNF Nat} {i v t : Nat} (hi : i ∈ indices f)
    (used : v ∈ (block f i).vars) (two : v ≠ 2) (four : v ≠ 4)
    (ht : t ∈ List.range (demand f)) :
    boost i v (other i t) ∈ crossRows (image f) := by
  have name : v ∈ targets (block f i) :=
    List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr used,by simp [two,four]⟩
  have votes := List.mem_map_of_mem (f := fun t => boost i v (other i t)) ht
  have inBoost : boost i v (other i t) ∈ boostRows f :=
    List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨v,name,votes⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_right _ inBoost),
    boost_crossing hi used (other_spec f i ht).2.2⟩

private theorem row_covers {g : CNF Nat} {r : Clause Nat} (hr : r ∈ crossRows g)
    {v : Nat} {b : Bool} (lit : (v,b) ∈ r) : covered g v = true :=
  List.contains_iff_mem.mpr (CNF.mem_vars.mpr ⟨r,hr,b,lit⟩)

private theorem target_covered {f : CNF Nat} {i v : Nat} (hi : i ∈ indices f)
    (used : v ∈ (block f i).vars) (two : v ≠ 2) (four : v ≠ 4) :
    covered (image f) (tag i v) = true := by
  have exists_ : 0 ∈ List.range (demand f) := by simp [demand]
  exact row_covers (b := false) (boost_member hi used two four exists_) (by simp [boost])

private theorem voter_row (f : CNF Nat) {j : Nat} (hj : j ∈ indices f) (pos : j ≠ 0) :
    ∃ i, boost i 0 j ∈ crossRows (image f) := by
  by_cases first : j = 1
  · subst j
    have hi : 2 ∈ indices f := List.mem_range.mpr (by unfold demand; omega)
    have ht : 0 ∈ List.range (demand f) := by simp [demand]
    have row := boost_member hi (block_anchor f 2 (v := 0) (by decide)) (by decide) (by decide) ht
    exact ⟨2,by simpa only [other,show 0+1 < 2 by decide,ite_true] using row⟩
  · have size : j < demand f + 2 := List.mem_range.mp hj
    have hi : 0 ∈ indices f := by simp [indices]
    have ht : j-2 ∈ List.range (demand f) := List.mem_range.mpr (by omega)
    have row := boost_member hi (block_anchor f 0 (v := 0) (by decide)) (by decide) (by decide) ht
    have eq : other 0 (j-2) = j := by simp only [other,Nat.not_lt_zero,ite_false]; omega
    exact ⟨0,eq ▸ row⟩

attribute [local irreducible] image

theorem missing_only_main_anchors (f : CNF Nat) :
    ∀ v ∈ missing (image f), v = tag 0 2 ∨ v = tag 0 4 := by
  intro v hv
  obtain ⟨h,absent⟩ := List.mem_filter.mp hv
  have never : covered (image f) v ≠ true := by
    simpa only [covered,Bool.not_eq_true',← Bool.not_eq_true] using absent
  obtain ⟨i,hi,u,hu,rfl⟩ := image_name (f := f) (CNF.mem_distinctVars.mp h)
  by_cases either : u = 2 ∨ u = 4
  · by_cases zero : i = 0
    · subst i
      exact either.elim (fun h => Or.inl (congrArg (tag 0) h)) (fun h => Or.inr (congrArg (tag 0) h))
    · obtain ⟨j,hr⟩ := voter_row f hi zero
      rcases either with rfl | rfl
      · exact (never (row_covers (b := false) hr (by simp [boost]))).elim
      · exact (never (row_covers (b := false) hr (by simp [boost]))).elim
  · exact (never (target_covered hi hu (fun h => either (Or.inl h)) (fun h => either (Or.inr h)))).elim

theorem image_missing_bound (f : CNF Nat) : (missing (image f)).length ≤ 2 := by
  have uniq : (missing (image f)).Nodup :=
    (CNF.nodup_distinctVars _).sublist List.filter_sublist
  have inside : (missing (image f)).toFinset ⊆ ({tag 0 2,tag 0 4} : Finset Nat) := by
    intro v hv
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      missing_only_main_anchors f v (List.mem_toFinset.mp hv)
  have bound := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup uniq] at bound
  exact bound.trans ((Finset.card_insert_le ..).trans (by simp))

theorem observed_exact {f : CNF Nat} (negative : ∀ r ∈ crossRows f, ∀ l ∈ r, l.2 = false)
    (flip : Nat → Bool) (v : Nat) :
    observed (PolarityChange.formula flip f) v = (flip v && covered f v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [observed,List.any_eq_true,CommonPivot.hasSign_iff,crossRows_changed,
    Bool.and_eq_true,covered,List.contains_iff_mem]
  constructor
  · rintro ⟨q,hq,hit⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have old := (changed_lit flip r v true).mp hit
    have bit := negative r hr _ old
    refine ⟨?_,CNF.mem_vars.mpr ⟨r,hr,signedValue true (flip v),old⟩⟩
    cases h : flip v <;> simp [signedValue,h] at bit ⊢
  · rintro ⟨flag,old⟩
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp old
    have neg := negative r hr (v,b) lit
    have zero : b = false := neg
    subst b
    have wanted : (v,signedValue true (flip v)) ∈ r := by simpa [flag,signedValue] using lit
    exact ⟨_,List.mem_map_of_mem hr,(changed_lit flip r v true).mpr wanted⟩

private theorem subset_offered (names : List Nat) (p : Nat → Bool) (size : names.length ≤ 2) :
    names.filter p ∈ [] :: (names.map fun v => [v]) ++ [names] := by
  cases names with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => cases h : p a <;> simp [h]
    | cons b rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
      subst rest
      cases ha : p a <;> cases hb : p b <;> simp [ha,hb]

private theorem correct_guess (f : CNF Nat)
    (negative : ∀ r ∈ crossRows f, ∀ l ∈ r, l.2 = false) (size : (missing f).length ≤ 2)
    (flip : Nat → Bool) :
    ∃ extra ∈ choices (PolarityChange.formula flip f),
      ∀ v ∈ f.vars, inferred (PolarityChange.formula flip f) extra v = flip v := by
  let g := PolarityChange.formula flip f
  let extra := (missing g).filter flip
  have cap : (missing g).length ≤ 2 := by
    rw [show missing g = missing f from missing_changed ..]
    exact size
  refine ⟨extra,?_,?_⟩
  · unfold choices
    rw [List.take_of_length_le cap]
    exact subset_offered _ _ cap
  · intro v hv
    have present : v ∈ g.distinctVars := by
      apply CNF.mem_distinctVars.mpr
      simpa only [g,PolarityChange.vars_formula] using hv
    have extraCorrect : extra.contains v = (!covered f v && flip v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,extra,missing_eq_filter,List.mem_filter,present,covered_changed,
        g,true_and,Bool.and_eq_true]
    rw [inferred,extraCorrect,show observed g v = _ from observed_exact negative flip v]
    cases covered f v <;> cases flip v <;> rfl

private theorem formula_congr {f : CNF Nat} {a b : Nat → Bool}
    (agree : ∀ v ∈ f.vars, a v = b v) : PolarityChange.formula a f = PolarityChange.formula b f := by
  apply List.map_congr_left
  intro r hr
  apply List.map_congr_left
  intro l hl
  have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
  simp only [PolarityChange.lit,agree l.1 live]

theorem reconstruct_of_negative (f : CNF Nat)
    (negative : ∀ r ∈ crossRows f, ∀ l ∈ r, l.2 = false) (size : (missing f).length ≤ 2)
    (flip : Nat → Bool) :
    ∃ extra ∈ choices (PolarityChange.formula flip f),
      PolarityChange.formula (inferred (PolarityChange.formula flip f) extra)
        (PolarityChange.formula flip f) = f := by
  obtain ⟨extra,choice,agree⟩ := correct_guess f negative size flip
  refine ⟨extra,choice,?_⟩
  have eq := formula_congr (f := PolarityChange.formula flip f)
    (a := inferred (PolarityChange.formula flip f) extra) (b := flip) (fun v h => by
    rw [PolarityChange.vars_formula] at h
    exact agree v h)
  rw [eq,PolarityChange.formula_inverse]

theorem reconstruct_orientation (f : CNF Nat) (flip : Nat → Bool) :
    ∃ extra ∈ choices (PolarityChange.formula flip (image f)),
      PolarityChange.formula (inferred (PolarityChange.formula flip (image f)) extra)
        (PolarityChange.formula flip (image f)) = image f :=
  reconstruct_of_negative (image f) (fun _ => cross_negative (f := f)) (image_missing_bound f) flip

theorem aligned_recovers_main {f : CNF Nat} (shape : DistinctThree f) (flip : Nat → Bool) :
    step (PolarityChange.formula flip (image f)) ⊆
      PolarityChange.formula flip (copy f 0) := by
  let g := PolarityChange.formula flip (image f)
  obtain ⟨extra,hc,original⟩ := reconstruct_orientation f flip
  have trialExact : trial g extra = GuardDiscovery.marked (image f) := by
    rw [trial_eq,original,certified,ite_eq_left (GuardDiscovery.image_safe shape)]
  have sub : (GuardDiscovery.marked (image f)).toFinset ⊆ (selected g).toFinset := by
    intro v hv
    rw [← trialExact] at hv
    exact List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨extra,hc,List.mem_toFinset.mp hv⟩))
  intro r hr
  obtain ⟨kept,free⟩ := UniformAutarky.mem_erase.mp hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp kept
  have fromOld : q ∈ GuardDiscovery.step (image f) := by
    rw [GuardDiscovery.step,ite_eq_left (GuardDiscovery.image_safe shape)]
    refine UniformAutarky.mem_erase.mpr ⟨hq,fun l hl marked => ?_⟩
    exact free (PolarityChange.lit flip l) (List.mem_map_of_mem hl) (sub marked)
  exact List.mem_map_of_mem (GuardDiscovery.recovered_main shape q fromOld)

end CanonicalResidual.GuardAlignment

#print axioms CanonicalResidual.GuardAlignment.image_missing_bound
#print axioms CanonicalResidual.GuardAlignment.reconstruct_orientation
#print axioms CanonicalResidual.GuardAlignment.aligned_recovers_main
