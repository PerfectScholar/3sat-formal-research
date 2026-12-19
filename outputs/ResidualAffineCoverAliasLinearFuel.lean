import ResidualAffineCoverAliasSaturation

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.LinearFuel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

set_option maxRecDepth 7000
set_option maxHeartbeats 850000

private def image (f : CNF Nat) (x : Nat) : Option Nat :=
  match Backbone.lookup (table f,x) with
  | (none,r) => some r.1
  | (some _,_) => none

private theorem image_of_free {f : CNF Nat} {l : Literal Nat}
    (free : (Backbone.view (table f,l)).1.isSome = false) :
    image f l.1 = some (Backbone.view (table f,l)).2.1 := by
  rcases l with ⟨x,b⟩
  rcases reading : Backbone.lookup (table f,x) with ⟨fixed,r⟩
  cases fixed <;> cases b <;> simp
    [image,Backbone.view,reading,ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.flip] at free ⊢

private theorem free_of_image {f : CNF Nat} {l : Literal Nat} {v : Nat}
    (hit : image f l.1 = some v) : (Backbone.view (table f,l)).1.isSome = false := by
  rcases l with ⟨x,b⟩
  rcases reading : Backbone.lookup (table f,x) with ⟨fixed,r⟩
  cases fixed <;> simp [image,Backbone.view,reading] at hit ⊢

private theorem row_payload {f : CNF Nat} {r : Clause Nat} (used : r ∈ quotient f) :
    SignedPropagationSubstitution.tautology r = false ∧
    ∃ s ∈ f, r =
      (((s.map fun l => Backbone.view (table f,l)).filter fun v => !v.1.isSome).map Prod.snd).dedup := by
  obtain ⟨mapped,clean⟩ := List.mem_filter.mp used
  obtain ⟨s,hs,written⟩ := List.mem_filterMap.mp mapped
  unfold Backbone.row Backbone.residual at written
  refine ⟨by simpa only [Bool.not_eq_true'] using clean,s,hs,?_⟩
  split at written
  · contradiction
  · exact (Option.some.inj written).symm

theorem quotient_normalized (f : CNF Nat) : Normalized (quotient f) := by
  intro r hr
  obtain ⟨clean,s,_,rfl⟩ := row_payload hr
  exact ⟨List.nodup_dedup _,clean⟩

private theorem preimage {f : CNF Nat} {v : Nat} (used : v ∈ (quotient f).vars) :
    ∃ x ∈ f.vars,image f x = some v ∧ v ≤ x := by
  obtain ⟨r,hr,b,onRow⟩ := CNF.mem_vars.mp used
  obtain ⟨_,s,hs,rfl⟩ := row_payload hr
  obtain ⟨_,present,target⟩ := List.mem_map.mp (List.mem_dedup.mp onRow)
  obtain ⟨mapped,retained⟩ := List.mem_filter.mp present
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mapped
  have named := CNF.mem_vars.mpr ⟨s,hs,l.2,hl⟩
  have free : (Backbone.view (table f,l)).1.isSome = false := by
    simpa only [Bool.not_eq_true'] using retained
  have edit := view_contract named free
  change (Backbone.view (table f,l)).2 = (v,b) at target
  have name := congrArg Prod.fst target
  change (Backbone.view (table f,l)).2.1 = v at name
  rw [← name]
  exact ⟨l.1,named,image_of_free free,edit.2.elim Nat.le_of_lt (fun h => (congrArg Prod.fst h).le)⟩

private theorem image_identity {f : CNF Nat} (survives : f.vars ⊆ (quotient f).vars)
    {x : Nat} (used : x ∈ f.vars) : image f x = some x := by
  by_contra changed
  let moved := f.vars.toFinset.filter fun v => image f v ≠ some v
  have existsMoved : moved.Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr used,changed⟩⟩
  let top := moved.max' existsMoved
  have ⟨topLive,topMoved⟩ := Finset.mem_filter.mp (Finset.max'_mem moved existsMoved)
  obtain ⟨y,hy,target,le⟩ := preimage (survives (List.mem_toFinset.mp topLive))
  have diff : top ≠ y := by
    intro same
    subst y
    exact topMoved target
  have yMoved : y ∈ moved := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy,fun unchanged =>
    diff (Option.some.inj (target.symm.trans unchanged))⟩
  exact diff (Nat.le_antisymm le (Finset.le_max' moved y yMoved))

private theorem view_of_image_identity {f : CNF Nat} {l : Literal Nat} (used : l.1 ∈ f.vars)
    (imageId : image f l.1 = some l.1) : Backbone.view (table f,l) = (none,l) := by
  let v := Backbone.view (table f,l)
  have free : v.1.isSome = false := free_of_image imageId
  have none : v.1 = Option.none := by cases q : v.1 <;> simp_all
  have sameName : l.1 = v.2.1 := Option.some.inj (imageId.symm.trans (image_of_free free))
  have edit := (view_contract used free).2
  have sameLit : v.2 = l := edit.resolve_left (not_lt_of_ge sameName.le)
  exact Prod.ext none sameLit

private theorem names_set_subset (f : CNF Nat) : (quotient f).vars.toFinset ⊆ f.vars.toFinset :=
  fun _ h => List.mem_toFinset.mpr (names_subset f (List.mem_toFinset.mp h))

theorem names_count_le (f : CNF Nat) : (quotient f).distinctVars.length ≤ f.distinctVars.length := by
  simp only [CNF.length_distinctVars]
  exact Finset.card_le_card (names_set_subset f)

theorem fixed_of_same_count {f : CNF Nat} (normal : Normalized f)
    (count : f.distinctVars.length ≤ (quotient f).distinctVars.length) : Fixed f := by
  have sizes : f.vars.toFinset.card ≤ (quotient f).vars.toFinset.card := by
    rw [CNF.length_distinctVars,CNF.length_distinctVars] at count
    exact count
  have same := Finset.eq_of_subset_of_card_le (names_set_subset f) sizes
  have survives : f.vars ⊆ (quotient f).vars := fun _ h => List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr h)
  exact fixed_of_identity_views normal (fun _ used => view_of_image_identity used (image_identity survives used))

theorem fewer_names_of_change {f : CNF Nat} (normal : Normalized f) (changes : ¬ Fixed f) :
    (quotient f).distinctVars.length < f.distinctVars.length :=
  lt_of_not_ge (fun count => changes (fixed_of_same_count normal count))

theorem fixed_after_normalized (n : Nat) (f : CNF Nat) (normal : Normalized f)
    (enough : f.distinctVars.length ≤ n) : Fixed (quotient^[n] f) := by
  induction n generalizing f with
  | zero =>
    change Fixed f
    by_contra changes
    have lower := fewer_names_of_change normal changes
    omega
  | succ n ih =>
    by_cases stop : Fixed f
    · rwa [iterate_of_fixed stop]
    · rw [Function.iterate_succ_apply]
      have lower := fewer_names_of_change normal stop
      exact ih _ (quotient_normalized f) (by omega)

def quota (f : CNF Nat) : Nat := f.distinctVars.length + 1

theorem fixed_after_quota (f : CNF Nat) : Fixed (quotient^[quota f] f) := by
  rw [quota,Function.iterate_succ_apply]
  exact fixed_after_normalized _ _ (quotient_normalized f) (names_count_le f)

def close (f : CNF Nat) : CNF Nat := (tick^[quota f] (false,f)).2

theorem close_eq (f : CNF Nat) : close f = Saturation.close f := by
  rw [close,Saturation.close,(rounds f _).2,(rounds f _).2]
  have old : Fixed (quotient^[fuel f] f) := by
    simpa only [Saturation.close,(rounds f _).2] using Saturation.close_fixed f
  calc
    _ = quotient^[fuel f + quota f] f := by rw [Function.iterate_add_apply,iterate_of_fixed (fixed_after_quota f)]
    _ = quotient^[quota f + fuel f] f := by rw [Nat.add_comm]
    _ = _ := by rw [Function.iterate_add_apply,iterate_of_fixed old]

theorem close_fixed (f : CNF Nat) : Fixed (close f) := close_eq f ▸ Saturation.close_fixed f

theorem close_exact (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  rw [close_eq]
  exact Saturation.close_exact f

private abbrev C := encCNF
private abbrev B := encBool
private abbrev State := encPair B C

theorem quota_poly : ComputableInPolyTime quota C encUnary :=
  unary_add' ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)) (const 1)

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close C C := by
  have trace := iterate_of_bounded_growth (encIn := C) (encState := State)
    quota_poly ((const false (encOut := B)).prod (id' (encIn := C))) tick_poly
    (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact trace.snd'

def run (f : CNF Nat) : Option Bool :=
  (SourceBackdoor.attempt (close f)).orElse (fun _ => AliasQuotient.run f)

theorem run_eq (f : CNF Nat) : run f = Saturation.run f := by
  rw [run,close_eq]
  rfl

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  Saturation.run_exact ((run_eq f).symm.trans hit)

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (SourceBackdoor.attempt_poly.comp close_poly) AliasQuotient.run_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.LinearFuel
