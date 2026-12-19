import ResidualAffineCoverGuardResynthesizeScan
import ResidualProbeLinearSeedTriangleBarrier

/-! A triangle-free linear instance cannot acquire a new rank-three
exclusion through rank-one closure. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open DistinctSupports (support support_mem)
open Linear (Nonzero query make_pins rank_stays_large_of_free)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (make shift shift_good)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier (union_thin noTriangle_at)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape)

set_option maxRecDepth 12100
set_option maxHeartbeats 1800000

private theorem excludes_on_pins {r : Clause Nat} (well : r.IsExactThreeDistinct)
    {s : Finset Nat} (inside : support r ⊆ s) {b a : Assignment} (outside : ¬ (make r).Holds b)
    (on : (pinRows s b).Holds a) : ¬ (make r).Holds a := by
  intro hit
  have equals := (pinRows_exact ..).mp on
  have row := (make_pins well a).mp hit
  exact outside ((make_pins well b).mpr (fun v hv => (equals v (inside hv)).symm.trans (row v hv)))

theorem fresh_trial_needs_third {f : CNF Nat} (linear : HornPair.LinearThree f)
    (nz : Nonzero f) {h : Equations} (accepted : Certified (query f) h) :
    ∃ c ∈ f,∃ d ∈ f,c ≠ d ∧ (support c ∩ support d).card = 1 ∧
      ∃ r ∈ f,r ≠ c ∧ r ≠ d ∧ 1 < (support r ∩ (support c ∪ support d)).card := by
  obtain ⟨width,live,refuted,fresh⟩ := accepted
  rcases reconstruction_with_exit linear nz width live refuted with same | exits
  · obtain ⟨c,hc,law⟩ := same
    exact (fresh (make c) (List.mem_map_of_mem hc) law).elim
  · obtain ⟨c,hc,d,hd,apart,inter,_,b,cOff,dOff,within⟩ := exits
    refine ⟨c,hc,d,hd,apart,inter,?_⟩
    by_contra absent
    let s := support c ∪ support d
    let board := pinRows s b
    have stable : AffineCoverClosure.Stable (query f).2 board := by
      intro rows used compatible
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      have well := CoveredPivot.Linear.exact_three linear r hr
      by_cases rc : r = c
      · subst r
        obtain ⟨a,both⟩ := compatible
        obtain ⟨hit,pins⟩ := (holds_append ..).mp both
        exact (excludes_on_pins well Finset.subset_union_left cOff pins hit).elim
      · by_cases rd : r = d
        · subst r
          obtain ⟨a,both⟩ := compatible
          obtain ⟨hit,pins⟩ := (holds_append ..).mp both
          exact (excludes_on_pins well Finset.subset_union_right dOff pins hit).elim
        · have thin : (support r ∩ s).card ≤ 1 := by
            by_contra bad
            change ¬ (support r ∩ (support c ∪ support d)).card ≤ 1 at bad
            exact absent ⟨r,hr,rc,rd,by omega⟩
          have total := (linear.1 r hr).2
          have split := Finset.card_sdiff_add_card_inter (support r) s
          exact rank_stays_large_of_free (pinRows_exact s b) well (by omega) (nz r hr) compatible
    have boardLive : XORSAT.Satisfiable board := ⟨b,(pinRows_exact ..).mpr (fun _ _ => rfl)⟩
    have openTrial := closed_alive within stable boardLive
    rw [openTrial] at refuted
    contradiction

theorem triangle_trial_reuses_denial {f : CNF Nat} (linear : HornPair.LinearThree f)
    (triangle : NoTriangle f) (nz : Nonzero f) {h : Equations}
    (width : rank [] h = 3) (live : XORSAT.Satisfiable h)
    (refuted : impossible (query f) h = true) :
    ∃ c ∈ f,∀ a : Assignment,h.Holds a ↔ (make c).Holds a := by
  by_contra absent
  have accepted : Certified (query f) h := ⟨width,live,refuted,fun d used same => by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    exact absent ⟨c,hc,same⟩⟩
  obtain ⟨c,hc,d,hd,apart,inter,r,hr,rc,rd,large⟩ := fresh_trial_needs_third linear nz accepted
  have picked : (support c ∩ support d).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := picked
  obtain ⟨vc,vd⟩ := Finset.mem_inter.mp hv
  have thin := union_thin linear (noTriangle_at triangle hc) hc hd hr apart (Ne.symm rd) rc vc vd
  omega

theorem find_none_triangle {f : CNF Nat} (shape : Shape f) (nz : Nonzero f) :
    find f = none := by
  cases found : find f with
  | none => rfl
  | some h =>
    obtain ⟨width,live,refuted,fresh⟩ := find_exact found
    obtain ⟨c,hc,same⟩ := triangle_trial_reuses_denial shape.1 shape.2 nz width live refuted
    exact (fresh (make c) (List.mem_map_of_mem hc) same).elim

theorem find_shift_none_triangle {f : CNF Nat} (shape : Shape f) :
    find (shift f) = none := by
  apply find_none_triangle (shape.relabel (name := (· + 1)) (fun _ _ same => Nat.add_right_cancel same))
  have good := shift_good (CoveredPivot.Linear.exact_three shape.1)
  intro c hc zero
  obtain ⟨lit,used,eq⟩ := support_mem.mp zero
  have check := List.all_eq_true.mp (good.2 c hc) lit used
  simp [eq] at check

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
