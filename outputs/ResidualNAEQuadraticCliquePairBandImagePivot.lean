import ResidualNAEQuadraticCliquePairBandImageLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

set_option maxHeartbeats 2100000

attribute [local irreducible] pad

private theorem flip_renamed_pair (f : Nat → Nat) (u : Nat) (b i : Bool) :
    (if i then ((renamedPair f u b).2,(renamedPair f u b).1) else renamedPair f u b) =
      renamedPair f u (b ^^ i) := by
  cases b <;> cases i <;> rfl

private theorem xor_swaps (a b i j : Bool) : ((a ^^ i) ^^ (b ^^ j)) = ((a ^^ b) ^^ (i ^^ j)) := by
  cases a <;> cases b <;> cases i <;> cases j <;> rfl

private theorem aligned_inside_sign {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r u v : Nat} (hr : r ∈ owners (Budget.normalize e).2) (hu : u ∈ owners (Budget.normalize e).2)
    (hv : v ∈ owners (Budget.normalize e).2) (inside : signBand r = true)
    (ru : r ≠ u) (rv : r ≠ v) (uv : u ≠ v) :
    let es := (relabel f (pad e)).2
    let key := fun x => edge (f (anchor x)) (f (mate x))
    negative es (align es (key r) (key u)) (align es (key r) (key v)) = (signBand u || signBand v) := by
  dsimp only
  let es := (relabel f (pad e)).2
  let key := fun x => edge (f (anchor x)) (f (mate x))
  have sign (x y : Nat) (off : x ≠ y) (hx : x ∈ owners (Budget.normalize e).2)
      (hy : y ∈ owners (Budget.normalize e).2) :
      negative es (key x) (key y) = ((signBand x && signBand y) ^^ (edgeFlip f x ^^ edgeFlip f y)) := by
    change negative es (edge (f (anchor x)) (f (mate x))) (edge (f (anchor y)) (f (mate y))) = _
    rw [renamed_pair_sorted f x,renamed_pair_sorted f y]
    exact renamed_pair_sign inj e off hx hy _ _
  have toggle (i j : Bool) : negative es (if i then ((key u).2,(key u).1) else key u)
      (if j then ((key v).2,(key v).1) else key v) = (negative es (key u) (key v) ^^ (i ^^ j)) := by
    have U : key u = renamedPair f u (edgeFlip f u) := renamed_pair_sorted f u
    have V : key v = renamedPair f v (edgeFlip f v) := renamed_pair_sorted f v
    rw [sign u v uv hu hv,U,V,flip_renamed_pair,flip_renamed_pair,
      renamed_pair_sign inj e uv hu hv,xor_swaps]
    simp only [Bool.xor_assoc]
  rw [align_sign es (key r) (key u) (key v) toggle,pivotSign,
    sign r u ru hr hu,sign r v rv hr hv,sign u v uv hu hv,inside]
  cases signBand u <;> cases signBand v <;>
    cases edgeFlip f r <;> cases edgeFlip f u <;> cases edgeFlip f v <;> rfl

private theorem edge_sorted (x y : Nat) : edge (edge x y).1 (edge x y).2 = edge x y := by
  have ordered : (edge x y).1 ≤ (edge x y).2 := by unfold edge; split <;> omega
  have same (p : Key) (le : p.1 ≤ p.2) : edge p.1 p.2 = p := by simp [edge,le]
  exact same _ ordered

theorem frame_rejects_inside {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (inside : signBand r = true) :
    frameCheck (frameFor f e r) = false := by
  let ns := owners (Budget.normalize e).2
  let image := (relabel f (pad e)).2
  let key := fun x => edge (f (anchor x)) (f (mate x))
  let selected := fun u => align image (key r) (key u)
  let frame := frameFor f e r
  let alt := if r = 8 then 9 else 8
  have altOff : r ≠ alt := by unfold alt; split <;> omega
  have altBand : signBand alt = true := by unfold alt; split <;> decide
  have alt8 : 8 ≤ alt := by unfold alt; split <;> omega
  have alt16 : alt < 16 := by unfold alt; split <;> omega
  have r8 : 8 ≤ r := (of_decide_eq_true inside).1
  have reserve (u : Nat) (top : u < 16) : u ∈ ns :=
    List.mem_append_left _ (List.mem_range.mpr top)
  have pick {u : Nat} (hu : u ∈ ns) : selected u ∈ frame.2.1 := by
    have keyMem : key u ∈ lockCandidates (scale image) image :=
      (lock_candidates_relabel f e).mpr ⟨u,hu,rfl⟩
    exact List.mem_map_of_mem (f := align image (key r)) keyMem
  have sorted (u : Nat) : edge (selected u).1 (selected u).2 = key u := by
    unfold selected align
    split
    · exact (edge_swap _ _).trans (edge_sorted _ _)
    · exact edge_sorted _ _
  have own : Function.Injective selected := by
    intro u v same
    have eq := congrArg (fun p : Key => edge p.1 p.2) same
    rw [sorted,sorted] at eq
    rcases (edge_matches _ _ _ _).mp eq with ⟨one,_⟩ | ⟨one,_⟩
    · exact anchor_eq_anchor.mp (inj one)
    · exact (anchor_ne_mate _ _ (inj one)).elim
  have outsideNeg (u : Nat) (hu : u < 8) :
      selected u ∈ frame.2.2 := by
    have uOff : r ≠ u := by omega
    have diff : u ≠ alt := by omega
    have hu' := reserve u (by omega)
    apply List.mem_filter.mpr
    refine ⟨pick hu',List.any_eq_true.mpr ⟨selected alt,pick (reserve alt alt16),?_⟩⟩
    have yes := aligned_inside_sign inj e hr hu' (reserve alt alt16) inside uOff altOff diff
    change negative image (selected u) (selected alt) = _ at yes
    rw [altBand,Bool.or_true] at yes
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun h => diff (own h)),yes⟩
  have insideNeg : selected alt ∈ frame.2.2 := by
    have r0 : r ≠ 0 := by omega
    have diff : alt ≠ 0 := by omega
    apply List.mem_filter.mpr
    refine ⟨pick (reserve alt alt16),List.any_eq_true.mpr ⟨selected 0,pick (reserve 0 (by decide)),?_⟩⟩
    have yes := aligned_inside_sign inj e hr (reserve alt alt16) (reserve 0 (by decide)) inside altOff r0 diff
    change negative image (selected alt) (selected 0) = _ at yes
    rw [altBand,Bool.true_or] at yes
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun h => diff (own h)),yes⟩
  let nine := List.range 8 ++ [alt]
  have nd : nine.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_range,by simp,List.disjoint_left.mpr ?_⟩
    intro a ha hb
    have small := List.mem_range.mp ha
    have equal := List.mem_singleton.mp hb
    omega
  have all : (nine.map selected) ⊆ frame.2.1.filter frame.2.2.contains := by
    intro p hp
    obtain ⟨u,used,rfl⟩ := List.mem_map.mp hp
    apply List.mem_filter.mpr
    rcases List.mem_append.mp used with small | equal
    · have n := List.mem_range.mp small
      exact ⟨pick (reserve u (by omega)),List.contains_iff_mem.mpr (outsideNeg u n)⟩
    · have eq := List.mem_singleton.mp equal
      subst u
      exact ⟨pick (reserve alt alt16),List.contains_iff_mem.mpr insideNeg⟩
  have large := (nd.map own).length_le_of_subset all
  rw [List.length_map] at large
  have size : nine.length = 9 := by simp [nine]
  have wide : ¬ (frame.2.1.filter frame.2.2.contains).length ≤ 8 := by omega
  change frameCheck frame = false
  simp only [frameCheck,decide_eq_false wide,Bool.and_false]

#print axioms frame_rejects_inside

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
