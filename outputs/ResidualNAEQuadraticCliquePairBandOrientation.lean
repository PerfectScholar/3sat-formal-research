import ResidualNAEQuadraticCliquePairBandDiscovery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Recover

set_option maxHeartbeats 2000000

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

attribute [local irreducible] pad

def renamedPair (f : Nat → Nat) (u : Nat) (b : Bool) : Key :=
  (f (point u b),f (point u (!b)))

def edgeFlip (f : Nat → Nat) (u : Nat) : Bool :=
  decide (f (mate u) < f (anchor u))

theorem point_owner (u : Nat) (b : Bool) : point u b / 2 = u := by
  cases b <;> simp [point]

theorem renamed_pair_sorted (f : Nat → Nat) (u : Nat) :
    edge (f (anchor u)) (f (mate u)) = renamedPair f u (edgeFlip f u) := by
  by_cases h : f (anchor u) ≤ f (mate u)
  · have no := not_lt_of_ge h
    simp [edge,renamedPair,edgeFlip,point,h,no]
  · have yes := lt_of_not_ge h
    simp [edge,renamedPair,edgeFlip,point,h,yes]

theorem renamed_pair_sign {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {u v : Nat} (off : u ≠ v) (hu : u ∈ owners (Budget.normalize e).2)
    (hv : v ∈ owners (Budget.normalize e).2) (b c : Bool) :
    negative (relabel f (pad e)).2 (renamedPair f u b) (renamedPair f v c) =
      ((signBand u && signBand v) ^^ (b ^^ c)) := by
  unfold negative renamedPair
  rw [relabel_lookup (e := pad e) inj (pad_clean e) (point u b) (point v c)]
  exact padded_cross_polarity e off hu hv b c

private theorem negative_self {es : List Coupling} (clean : Fixed.Canonical es) (p : Key) :
    negative es p p = false := by
  have zero : TwoClasses.lookupWeight es p.1 p.1 = 0 := by
    by_contra h
    have used := lookup_present h
    have distinct := (clean.2 _ used).1.ne
    exact distinct (by simp [edge])
  simp [negative,zero]

theorem align_from_outside {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {u v : Nat} (hu : u ∈ owners (Budget.normalize e).2) (hv : v ∈ owners (Budget.normalize e).2)
    (outside : signBand u = false) :
    align (relabel f (pad e)).2 (edge (f (anchor u)) (f (mate u))) (edge (f (anchor v)) (f (mate v))) =
      renamedPair f v (edgeFlip f u) := by
  rw [renamed_pair_sorted f u,renamed_pair_sorted f v]
  by_cases h : u = v
  · subst v
    have clean := relabel_canonical inj (pad_clean e)
    have stop : negative (relabel f (pad e)).2 (renamedPair f u (edgeFlip f u))
        (renamedPair f u (edgeFlip f u)) = false := negative_self clean _
    simp [align,stop]
  · have sign := renamed_pair_sign inj e h hu hv (edgeFlip f u) (edgeFlip f v)
    rw [outside] at sign
    cases a : edgeFlip f u <;> cases b : edgeFlip f v <;>
      simp only [align,renamedPair,a,b,Bool.false_and,Bool.not_false,Bool.not_true,
        Bool.false_xor,Bool.true_xor] at sign ⊢ <;> rw [sign] <;> rfl

theorem proposal_from_outside {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    let image := relabel f (pad e)
    let k := scale image.2
    let ps := lockCandidates k image.2
    let pivot := edge (f (anchor r)) (f (mate r))
    let frame := proposal k image.2 ps pivot
    pivot ∈ ps ∧
      (∀ p, p ∈ frame.2.1 ↔ ∃ u ∈ owners (Budget.normalize e).2, p = renamedPair f u (edgeFlip f r)) ∧
      (∀ p, p ∈ frame.2.2 ↔ ∃ u ∈ owners (Budget.normalize e).2,
        signBand u = true ∧ p = renamedPair f u (edgeFlip f r)) := by
  dsimp only
  let image := relabel f (pad e)
  let ps := lockCandidates (scale image.2) image.2
  let pivot := edge (f (anchor r)) (f (mate r))
  let oriented := ps.map (align image.2 pivot)
  let ns := owners (Budget.normalize e).2
  let b := edgeFlip f r
  have reserve (u : Nat) (lt : u < 16) : u ∈ ns :=
    List.mem_append_left _ (List.mem_range.mpr lt)
  have oriented_eq (p : Key) :
      p ∈ oriented ↔ ∃ u ∈ ns, p = renamedPair f u b := by
    constructor
    · intro h
      obtain ⟨q,used,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,rfl⟩ := (lock_candidates_relabel f e).mp used
      exact ⟨u,hu,align_from_outside inj e hr hu outside⟩
    · rintro ⟨u,hu,rfl⟩
      exact List.mem_map.mpr ⟨_,(lock_candidates_relabel f e).mpr ⟨u,hu,rfl⟩,
        align_from_outside inj e hr hu outside⟩
  have point_injective : Function.Injective (fun u => f (point u b)) := by
    intro u v same
    have h := congrArg (· / 2) (inj same)
    simpa only [point_owner] using h
  have cross {u v : Nat} (off : u ≠ v) (hu : u ∈ ns) (hv : v ∈ ns) :
      negative image.2 (renamedPair f u b) (renamedPair f v b) = (signBand u && signBand v) := by
    simpa only [Bool.xor_self,Bool.xor_false] using renamed_pair_sign inj e off hu hv b b
  refine ⟨(lock_candidates_relabel f e).mpr ⟨r,hr,rfl⟩,oriented_eq,?_⟩
  intro p
  change p ∈ inferBand image.2 oriented ↔ _
  constructor
  · intro h
    obtain ⟨used,found⟩ := List.mem_filter.mp h
    obtain ⟨u,hu,rfl⟩ := (oriented_eq p).mp used
    obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp found
    obtain ⟨v,hv,rfl⟩ := (oriented_eq q).mp hq
    obtain ⟨off,neg⟩ := Bool.and_eq_true_iff.mp hit
    have uv : u ≠ v := fun eq => bne_iff_ne.mp off (congrArg (fun z => renamedPair f z b) eq)
    rw [cross uv hu hv] at neg
    exact ⟨u,hu,(Bool.and_eq_true_iff.mp neg).1,rfl⟩
  · rintro ⟨u,hu,neg,rfl⟩
    let v := if u = 8 then 9 else 8
    have uv : u ≠ v := by unfold v; split <;> omega
    have hv : v ∈ ns := reserve v (by unfold v; split <;> omega)
    have mark : signBand v = true := by unfold v; split <;> decide
    apply List.mem_filter.mpr
    refine ⟨(oriented_eq _).mpr ⟨u,hu,rfl⟩,List.any_eq_true.mpr ⟨renamedPair f v b,
      (oriented_eq _).mpr ⟨v,hv,rfl⟩,?_⟩⟩
    have names : renamedPair f u b ≠ renamedPair f v b := fun h => uv (point_injective (congrArg Prod.fst h))
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr names,by
      rw [cross uv hu hv,neg,mark]
      rfl⟩

theorem proposal_relabel_matching_and_band {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) :
    let image := relabel f (pad e)
    let k := scale image.2
    let ps := lockCandidates k image.2
    let pivot := edge (f (anchor 0)) (f (mate 0))
    let frame := proposal k image.2 ps pivot
    pivot ∈ ps ∧
      (∀ p, p ∈ frame.2.1 ↔ ∃ u ∈ owners (Budget.normalize e).2, p = renamedPair f u (edgeFlip f 0)) ∧
      (∀ p, p ∈ frame.2.2 ↔ ∃ u ∈ owners (Budget.normalize e).2,
        signBand u = true ∧ p = renamedPair f u (edgeFlip f 0)) :=
  proposal_from_outside inj e (List.mem_append_left _ (List.mem_range.mpr (by decide))) (by decide)

#print axioms align_from_outside
#print axioms proposal_from_outside
#print axioms proposal_relabel_matching_and_band

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
