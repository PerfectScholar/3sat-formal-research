import ResidualAutarkyProfile
import ResidualPolarityChange
import AutarkyPadding

/-! Clause frequencies recover a compatible polarity prescription even after arbitrary flips. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib.Logic.PL ScopePadding AutarkyWidth
open SignedPropagationSubstitution (signedValue)

private theorem row_contains_changed (mask : Nat → Bool) (r : Clause Nat) (v : Nat) (b : Bool) :
    (PolarityChange.row mask r).contains (v,b) =
      r.contains (v,signedValue b (mask v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,PolarityChange.row,List.mem_map]
  constructor
  · rintro ⟨⟨u,s⟩,used,eq⟩
    have name : u = v := congrArg Prod.fst eq
    subst u
    have bit : signedValue s (mask v) = b := congrArg Prod.snd eq
    have same : s = signedValue b (mask v) := by
      cases h : mask v <;> simp [signedValue,h] at bit ⊢ <;> simp [← bit]
    exact same ▸ used
  · intro used
    refine ⟨(v,signedValue b (mask v)),used,?_⟩
    cases h : mask v <;> simp [PolarityChange.lit,signedValue,h]

theorem occurrences_changed (mask : Nat → Bool) (f : CNF Nat) (v : Nat) (b : Bool) :
    occurrences (PolarityChange.formula mask f) (v,b) =
      occurrences f (v,signedValue b (mask v)) := by
  simp only [occurrences,PolarityChange.formula,List.filter_map,Function.comp_def,
    row_contains_changed,List.length_map]

private theorem preferred_aux (mask : Nat → Bool) (k : Nat) (f : CNF Nat) (v : Nat)
    (positive : 0 < v) (within : v < fenceSize (autarkyCap k)) :
    prefers (PolarityChange.formula mask (autarkyPad k f)) v = !mask v := by
  have margin : occurrences (autarkyPad k f) (v,false) < occurrences (autarkyPad k f) (v,true) :=
    autarkyPad_aux_count k f v positive within
  simp only [prefers,occurrences_changed]
  cases h : mask v
  · simpa [signedValue,h] using decide_eq_true margin
  · simpa [signedValue,h] using decide_eq_false (not_lt_of_ge margin.le)

theorem aux_in_domains (mask : Nat → Bool) (k : Nat) (f : CNF Nat) :
    Finset.range (fenceSize (autarkyCap k)) ⊆
      (domains (PolarityChange.formula mask (autarkyPad k f))).toFinset := by
  let g := PolarityChange.formula mask (autarkyPad k f)
  let override := if prefers g 0 = !mask 0 then none else some 0
  have inside : Finset.range (fenceSize (autarkyCap k)) ⊆ g.vars.toFinset := by
    intro v used
    apply List.mem_toFinset.mpr
    rw [show g.vars = (autarkyPad k f).vars from PolarityChange.vars_formula ..]
    exact ((autarkyPad_retains k f).names_eq v).mpr
      (aux_used (autarkyCap k) f (Finset.mem_range.mp used))
  have zero : 0 ∈ g.vars := List.mem_toFinset.mp (inside (Finset.mem_range.mpr (by simp [fenceSize])))
  have offered : override ∈ profiles g := by
    by_cases same : prefers g 0 = !mask 0 <;> simp [override,same,profiles,zero]
  apply domains_contains offered (PolarityChange.autarky_to_changed (autarkyPad_fence_autarky k f)) inside
  intro v used
  change profile g override v = signedValue true (mask v)
  have bit : signedValue true (mask v) = !mask v := by cases mask v <;> rfl
  rw [bit]
  by_cases hub : v = 0
  · subst v
    by_cases same : prefers g 0 = !mask 0
    · simp [profile,override,same]
    · cases h : mask 0 <;> cases p : prefers g 0 <;> simp_all [profile,override]
  · have base := preferred_aux mask k f v (Nat.pos_of_ne_zero hub) (Finset.mem_range.mp used)
    change prefers g v = !mask v at base
    by_cases same : prefers g 0 = !mask 0 <;> simp [profile,override,same,Ne.symm hub,base]

theorem step_padded_sublist (mask : Nat → Bool) (k : Nat) (f : CNF Nat) :
    (step (PolarityChange.formula mask (autarkyPad k f))).Sublist
      (PolarityChange.formula mask (f.relabel (renamed (autarkyCap k)))) := by
  let g := PolarityChange.formula mask (autarkyPad k f)
  let keep (r : Clause Nat) := r.all fun l => decide (fenceSize (autarkyCap k) ≤ l.1)
  have still : (step g).filter keep = step g := by
    apply List.filter_eq_self.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro l hl
    refine decide_eq_true (Nat.le_of_not_gt fun low => ?_)
    exact (UniformAutarky.mem_erase.mp hr).2 l hl
      (aux_in_domains mask k f (Finset.mem_range.mpr low))
  have filtered : g.filter keep =
      PolarityChange.formula mask (f.relabel (renamed (autarkyCap k))) := by
    rw [show g.filter keep = PolarityChange.formula mask ((autarkyPad k f).filter keep) from by
      simp [g,PolarityChange.formula,List.filter_map,PolarityChange.row,keep,
        List.all_map,Function.comp_def,PolarityChange.lit]
      rfl]
    rw [show (autarkyPad k f).filter keep = _ from autarkyPad_filter_source k f]
  have sub := (step_sublist g).filter keep
  rwa [still,filtered] at sub

theorem prepare_padded_sublist (mask : Nat → Bool) (k : Nat) (f : CNF Nat) :
    (prepare (PolarityChange.formula mask (autarkyPad k f))).Sublist
      (PolarityChange.formula mask (f.relabel (renamed (autarkyCap k)))) :=
  (prepare_round_sublist _).trans
    ((UniformAutarky.prepare_sublist _).trans (step_padded_sublist mask k f))

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.step_padded_sublist
#print axioms CanonicalResidual.AutarkyProfile.prepare_padded_sublist
