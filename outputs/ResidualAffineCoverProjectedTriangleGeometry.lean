import ResidualAffineCoverProjectedSourceNative
import ResidualScopeGuardStarTriangleFree

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

set_option maxRecDepth 14500
set_option maxHeartbeats 1700000

def boundary (c d : Clause Nat) (v : Nat) : Finset Nat := (support c ∪ support d).erase v

theorem card_le_length (r : Clause Nat) : (support r).card ≤ r.length := by
  unfold support
  exact (List.toFinset_card_le (r.map Prod.fst)).trans_eq (List.length_map ..)

theorem pair_boundary_size {f : CNF Nat} (linear : HornPair.LinearThree f)
    {c d : Clause Nat} {v : Nat} (hc : c ∈ f) (hd : d ∈ f) (apart : c ≠ d)
    (shared : v ∈ support c ∩ support d) : (boundary c d v).card = 4 := by
  have union := Finset.card_union_add_card_inter (support c) (support d)
  have matchOnly := linear.2 c hc d hd apart
  have positive : 0 < (support c ∩ support d).card := Finset.card_pos.mpr ⟨v,shared⟩
  have member : v ∈ support c ∪ support d := Finset.mem_union_left _ (Finset.mem_inter.mp shared).1
  rw [(linear.1 c hc).2,(linear.1 d hd).2] at union
  unfold boundary
  rw [Finset.card_erase_of_mem member]
  omega

theorem exterior_hits_boundary_once {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    {c d t : Clause Nat} {v : Nat} (hc : c ∈ f) (hd : d ∈ f) (ht : t ∈ f)
    (cd : c ≠ d) (dt : d ≠ t) (tc : t ≠ c) (pivot : v ∈ support c ∩ support d) :
    (support t ∩ boundary c d v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have xt := (Finset.mem_inter.mp hx).1
  have yt := (Finset.mem_inter.mp hy).1
  obtain ⟨xv,xcOr⟩ := Finset.mem_erase.mp (Finset.mem_inter.mp hx).2
  obtain ⟨yv,ycOr⟩ := Finset.mem_erase.mp (Finset.mem_inter.mp hy).2
  rcases Finset.mem_union.mp xcOr with xc | xd <;> rcases Finset.mem_union.mp ycOr with yc | yd
  · exact Finset.card_le_one.mp (linear.2 t ht c hc tc) x (Finset.mem_inter.mpr ⟨xt,xc⟩)
      y (Finset.mem_inter.mpr ⟨yt,yc⟩)
  · rcases quiet c hc d hd t ht cd dt tc v pivot y (Finset.mem_inter.mpr ⟨yd,yt⟩)
       x (Finset.mem_inter.mpr ⟨xt,xc⟩) with hv | same | hv
    · exact (yv hv.symm).elim
    · exact same.symm
    · exact (xv hv).elim
  · rcases quiet c hc d hd t ht cd dt tc v pivot x (Finset.mem_inter.mpr ⟨xd,xt⟩)
       y (Finset.mem_inter.mpr ⟨yt,yc⟩) with hv | same | hv
    · exact (xv hv.symm).elim
    · exact same
    · exact (yv hv).elim
  · exact Finset.card_le_one.mp (linear.2 t ht d hd dt.symm) x (Finset.mem_inter.mpr ⟨xt,xd⟩)
      y (Finset.mem_inter.mpr ⟨yt,yd⟩)

inductive Origin (f : CNF Nat) : Clause Nat → Type
  | original {r} (used : r ∈ f) : Origin f r
  | merged {r c d : Clause Nat} {v : Nat}
      (left : c ∈ f) (right : d ∈ f) (apart : c ≠ d) (pivot : v ∈ support c ∩ support d)
      (support_exact : support r = boundary c d v) (size : r.length = 4) : Origin f r

def Origin.parents {f : CNF Nat} {r : Clause Nat} : Origin f r → Finset (Clause Nat)
  | .original _ => {r}
  | .merged (c := c) (d := d) _ _ _ _ _ _ => {c,d}

structure Traced (f g : CNF Nat) where
  origin : ∀ r ∈ g, Origin f r
  isolated : ∀ r hr s hs, r ≠ s → Disjoint (origin r hr).parents (origin s hs).parents

theorem Origin.arity {f : CNF Nat} {r : Clause Nat} (linear : HornPair.LinearThree f) (source : Origin f r) :
    ((r.length = 3 ∨ r.length = 4) ∧ (support r).card = r.length) := by
  cases source with
  | original used =>
    obtain ⟨len,cap⟩ := linear.1 _ used
    exact ⟨Or.inl len,cap.trans len.symm⟩
  | merged hc hd apart shared view len =>
    rw [view,pair_boundary_size linear hc hd apart shared,len]
    exact ⟨Or.inr rfl,rfl⟩

theorem Origin.original_of_three {f : CNF Nat} {r : Clause Nat} (source : Origin f r)
    (three : r.length = 3) : r ∈ f ∧ source.parents = {r} := by
  cases source with
  | original here => exact ⟨here,rfl⟩
  | merged _ _ _ _ _ len => omega

private theorem intersections_le {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    {r s : Clause Nat} (left : Origin f r) (right : Origin f s) (apart : r ≠ s)
    (disjoint : Disjoint left.parents right.parents) :
    ((support r ∩ support s).card ≤ 2) ∧ (r.length = 3 ∨ s.length = 3 → (support r ∩ support s).card ≤ 1) := by
  have different {L R : Finset (Clause Nat)} (separate : Disjoint L R)
      {x y : Clause Nat} (hx : x ∈ L) (hy : y ∈ R) : x ≠ y :=
    fun eq => Finset.disjoint_left.mp separate hx (eq.symm ▸ hy)
  cases left with
  | original hr =>
    cases right with
    | original hs =>
      have one := linear.2 r hr s hs apart
      exact ⟨one.trans (by decide),fun _ => one⟩
    | merged hc hd cd pivot view len =>
      have no := exterior_hits_boundary_once linear quiet hc hd hr cd
        (different disjoint.symm (by simp [Origin.parents]) (by simp [Origin.parents]))
        (different disjoint (by simp [Origin.parents]) (by simp [Origin.parents])) pivot
      rw [view]
      exact ⟨no.trans (by decide),fun _ => no⟩
  | merged ha hb ab hinge leftView leftLen =>
    cases right with
    | original hs =>
      have no := exterior_hits_boundary_once linear quiet ha hb hs ab
        (different disjoint (by simp [Origin.parents]) (by simp [Origin.parents]))
        (different disjoint.symm (by simp [Origin.parents]) (by simp [Origin.parents])) hinge
      rw [leftView,Finset.inter_comm]
      exact ⟨no.trans (by decide),fun _ => no⟩
    | @merged c d v hc hd cd pivot rightView rightLen =>
      have bound {t : Clause Nat} (ht : t ∈ f) (present : t ∈ Origin.parents
          (Origin.merged (r := s) hc hd cd pivot rightView rightLen)) :
          (support t ∩ support r).card ≤ 1 := by
        rw [leftView]
        exact exterior_hits_boundary_once linear quiet ha hb ht ab
          (different disjoint (by simp [Origin.parents]) present)
          (different disjoint.symm present (by simp [Origin.parents])) hinge
      have a := bound hc (by simp [Origin.parents])
      have b := bound hd (by simp [Origin.parents])
      have subset : support r ∩ support s ⊆ (support c ∩ support r) ∪ (support d ∩ support r) := by
        intro x used
        obtain ⟨onLeft,onRight⟩ := Finset.mem_inter.mp used
        rw [rightView] at onRight
        rcases Finset.mem_union.mp (Finset.mem_erase.mp onRight).2 with cSide | dSide
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨cSide,onLeft⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨dSide,onLeft⟩)
      have total := (Finset.card_le_card subset).trans
        (Finset.card_union_le (support c ∩ support r) (support d ∩ support r))
      exact ⟨total.trans (by omega),fun small => by omega⟩

theorem Traced.overlap {f g : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    (cert : Traced f g) {r s : Clause Nat} (hr : r ∈ g) (hs : s ∈ g) (apart : r ≠ s) :
    ((support r ∩ support s).card ≤ 2) ∧ (r.length = 3 ∨ s.length = 3 → (support r ∩ support s).card ≤ 1) :=
  intersections_le linear quiet (cert.origin r hr) (cert.origin s hs) apart (cert.isolated r hr s hs apart)

theorem original_traced (f : CNF Nat) : Nonempty (Traced f f) :=
  ⟨⟨fun _ used => .original used,fun r _ s _ apart => by
    change Disjoint ({r} : Finset (Clause Nat)) {s}
    exact Finset.disjoint_singleton.mpr (by simpa using apart)⟩⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

