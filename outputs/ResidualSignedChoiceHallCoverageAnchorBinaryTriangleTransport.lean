import ResidualSignedChoiceHallCoverageAnchorBinaryTriangleBarrier
import ResidualSignedChoiceHallCoverageAnchorRecovery

/-! Keep the triangle-free obstruction through the signed-covering quotient. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open OccurrenceComponentCount (image normalize)
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)

set_option maxHeartbeats 2400000

private theorem normalized_nodup {f : CNF Nat} (shape : HornPair.LinearThree f) (distinct : f.Nodup) :
    (normalize f).Nodup := by
  have noEmpty : f.any List.isEmpty ≠ true := by
    intro found
    obtain ⟨r,h,empty⟩ := List.any_eq_true.mp found
    have size := (shape.1 r h).1
    rw [List.isEmpty_iff.mp empty] at size
    contradiction
  have noPad : f.map pad = f := by
    calc
      f.map pad = f.map id := List.map_congr_left (fun r hr => by simp [pad,(shape.1 r hr).1])
      _ = f := List.map_id _
  rw [OccurrenceComponentCount.normalize,OccurrenceBarrier.Connected.paddedInput,
    OccurrenceBarrier.Connected.nonemptyInput,ite_eq_right noEmpty,List.map_cons,noPad]
  refine List.nodup_cons.mpr ⟨fun used => ?_,distinct⟩
  have count := (shape.1 _ used).2
  have small : (support (pad OccurrenceBarrier.Connected.taut)).card = 1 := by decide
  omega

private structure Read (f : CNF Nat) (r : Clause Nat) where
  index : Fin f.length
  sequence : r = indexedQuotientRow f index
  signature : Matches f r f[index]
  kept : SignedPropagationSubstitution.tautology f[index] = false

private theorem read_clause {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3)
    {r : Clause Nat} (used : r ∈ rawQuotient f) : Nonempty (Read f r) := by
  obtain ⟨k,fits,byIndex,signed,kept⟩ := quotient_row_has_index three used
  exact ⟨⟨⟨k,fits⟩,byIndex,signed,kept⟩⟩

private theorem read_distinct {f : CNF Nat} (unique : f.Nodup)
    {r s : Clause Nat} (a : Read f r) (b : Read f s) (different : r ≠ s) :
    f[a.index] ≠ f[b.index] := by
  intro same
  have eq : a.index = b.index := (List.nodup_iff_injective_get.mp unique) same
  exact different (a.sequence.trans (congrArg (fun k : Fin f.length => indexedQuotientRow f k) eq)
    |>.trans b.sequence.symm)

private theorem read_support {f : CNF Nat} {r : Clause Nat} (a : Read f r) :
    (support r).image (parent f) = support f[a.index] := by
  classical
  ext v
  constructor
  · intro found
    obtain ⟨u,inR,rfl⟩ := Finset.mem_image.mp found
    obtain ⟨l,hit,rfl⟩ := support_mem.mp inR
    exact support_mem.mpr ⟨(parent f l.1,l.2),
      (matches_literal a.signature _ _).mpr ⟨l.1,hit,rfl⟩,rfl⟩
  · intro found
    obtain ⟨l,hit,rfl⟩ := support_mem.mp found
    obtain ⟨u,inR,eq⟩ := (matches_literal a.signature l.1 l.2).mp hit
    exact Finset.mem_image.mpr ⟨u,support_mem.mpr ⟨(u,l.2),inR,rfl⟩,eq⟩

theorem raw_quotient_shape {f : CNF Nat} (shape : Shape f) (unique : f.Nodup) :
    Shape (rawQuotient (normalize f)) := by
  classical
  let source := normalize f
  let g := rawQuotient source
  have three : ∀ r ∈ source,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r hr => (shape.1.1 r hr).1.le)
  have original := linear_source_recovers shape.1
  have nodup := normalized_nodup shape.1 unique
  let read (r : Clause Nat) (used : r ∈ g) := Classical.choice (read_clause three used)
  have member (r : Clause Nat) (used : r ∈ g) : source[(read r used).index] ∈ f := by
    have prior : source[(read r used).index] ∈ sourceCore source := by
      apply List.mem_filter.mpr
      refine ⟨List.getElem_mem _,?_⟩
      change (!SignedPropagationSubstitution.tautology source[(read r used).index]) = true
      simp only [Bool.not_eq_true']
      exact (read r used).kept
    exact (congrArg (fun rows => source[(read r used).index] ∈ rows) original).mp prior
  have lift (r : Clause Nat) (used : r ∈ g) {v : Nat} (live : v ∈ support r) :
      parent source v ∈ support source[(read r used).index] := by
    rw [← read_support (read r used)]
    exact Finset.mem_image.mpr ⟨v,live,rfl⟩
  have active {r : Clause Nat} (used : r ∈ g) {v : Nat} (live : v ∈ support r) : v ∈ g.vars := by
    obtain ⟨l,hit,rfl⟩ := support_mem.mp live
    exact CNF.mem_vars.mpr ⟨r,used,l.2,hit⟩
  have injective := quotient_parent_injective three
  constructor
  · constructor
    · intro r used
      refine ⟨(linear_quotient_shape shape.1 r used).1,?_⟩
      have inj : Set.InjOn (parent source) (support r : Set Nat) := fun _ a _ b =>
        injective (active used a) (active used b)
      rw [← Finset.card_image_of_injOn inj,read_support (read r used)]
      exact (shape.1.1 _ (member r used)).2
    · intro r hr s hs ne
      by_contra! many
      obtain ⟨v,hv,w,hw,apart⟩ := Finset.one_lt_card.mp many
      have a := Finset.mem_inter.mp hv
      have b := Finset.mem_inter.mp hw
      have there : parent source v ∈ support source[(read r hr).index] ∩ support source[(read s hs).index] :=
        Finset.mem_inter.mpr ⟨lift r hr a.1,lift s hs a.2⟩
      have also : parent source w ∈ support source[(read r hr).index] ∩ support source[(read s hs).index] :=
        Finset.mem_inter.mpr ⟨lift r hr b.1,lift s hs b.2⟩
      have notSame : parent source v ≠ parent source w := fun same =>
        apart (injective (active hr a.1) (active hr b.1) same)
      exact (not_lt_of_ge (shape.1.2 _ (member r hr) _ (member s hs) (read_distinct nodup _ _ ne)))
        (Finset.one_lt_card.mpr ⟨_,there,_,also,notSame⟩)
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    obtain ⟨xr,xs⟩ := Finset.mem_inter.mp hx
    obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
    obtain ⟨zt,zr⟩ := Finset.mem_inter.mp hz
    have xy := shape.2 _ (member r hr) _ (member s hs) _ (member t ht)
      (read_distinct nodup _ _ rs) (read_distinct nodup _ _ st) (read_distinct nodup _ _ tr)
      (parent source x) (Finset.mem_inter.mpr ⟨lift r hr xr,lift s hs xs⟩)
      (parent source y) (Finset.mem_inter.mpr ⟨lift s hs ys,lift t ht yt⟩)
      (parent source z) (Finset.mem_inter.mpr ⟨lift t ht zt,lift r hr zr⟩)
    exact xy.imp (injective (active hr xr) (active ht yt))
      (fun other => other.imp (injective (active ht yt) (active hr zr)) (injective (active hr zr) (active hr xr)))

theorem triangle_covering_stalled {f : CNF Nat} (shape : Shape f) (unique : f.Nodup)
    (survives : PureSweep.prepare (rawQuotient (normalize f)) ≠ []) : run (image f) = none := by
  let g := PureSweep.prepare (rawQuotient (normalize f))
  have gShape : Shape g := (raw_quotient_shape shape unique).subset (PureSweep.prepare_sublist _).subset
  have single : narrow g = g := narrow_fixed_if_ternary (fun r used =>
    ⟨(gShape.1.1 r used).1.ge,HornPair.linear_unique gShape.1 r used⟩)
  have shared : SharedPhases.refineRows (table (image f)) = g := by
    change narrow g = g
    exact single
  have stalled := triangle_core_stalled gShape.1 gShape.2 survives
  have skipped : attempt (image f) = none := by
    rw [attempt,shared,stalled]
    split <;> rfl
  have fallback : TightClosure.run (image f) = none :=
    OccurrenceComponentCount.image_fixed (fun r used => (shape.1.1 r used).1.le)
  simp [run,PureCleanup.resume,skipped,fallback]

theorem balanced_source_survives {f stable : CNF Nat} (shape : HornPair.LinearThree f) (inside : stable ⊆ f)
    (both : PureSweep.BothSigns stable) (present : stable ≠ []) :
    PureSweep.prepare (rawQuotient (normalize f)) ≠ [] := by
  let source := normalize f
  let g := rawQuotient source
  have three : ∀ r ∈ source,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r hr => (shape.1 r hr).1.le)
  have injective := quotient_parent_injective three
  have back {r : Clause Nat} (used : r ∈ stable) : ∃ q ∈ g, Matches source q r := by
    have inCore : r ∈ sourceCore source := (linear_source_recovers shape).symm ▸ inside used
    exact quotient_of_source_row three inCore
  have supports (n : Nat) {q : Clause Nat} (hq : q ∈ g)
      {r : Clause Nat} (hr : r ∈ stable) (m : Matches source q r) : q ∈ PureSweep.sweep^[n] g := by
    induction n generalizing q r with
    | zero => exact hq
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply List.mem_filter.mpr
      refine ⟨ih hq hr m,List.all_eq_true.mpr ?_⟩
      intro l inQ
      have onR : (parent source l.1,l.2) ∈ r := quotient_literal_survives m inQ
      obtain ⟨s,hs,opposite⟩ := both _ (CNF.mem_vars.mpr ⟨r,hr,l.2,onR⟩) (!l.2)
      obtain ⟨p,hp,paired⟩ := back hs
      obtain ⟨u,hit,who⟩ := (matches_literal paired _ _).mp opposite
      have same := injective (CNF.mem_vars.mpr ⟨p,hp,!l.2,hit⟩)
        (CNF.mem_vars.mpr ⟨q,hq,l.2,inQ⟩) who
      exact (PureSweep.occurs_iff ..).mpr ⟨p,ih hp hs paired,same ▸ hit⟩
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨q,hq,paired⟩ := back hr
  have survives : q ∈ PureSweep.prepare g := supports (g.length+1) hq hr paired
  intro gone
  rw [gone] at survives
  exact List.not_mem_nil survives

theorem balanced_triangle_covering_stalled {f stable : CNF Nat} (shape : Shape f) (unique : f.Nodup)
    (inside : stable ⊆ f) (both : PureSweep.BothSigns stable) (present : stable ≠ []) :
    run (image f) = none :=
  triangle_covering_stalled shape unique (balanced_source_survives shape.1 inside both present)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier
