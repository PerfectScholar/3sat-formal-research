import ResidualProbeSharedSeedPairCoverAvoidingTriangleNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

def sideAt (g : Edges) (v : Nat) : List Nat :=
  (vertices g).filter fun x => !adjacent g v x

def outside (g : Edges) (side : List Nat) : List Nat :=
  (vertices g).filter fun x => !side.contains x

theorem mem_sideAt {g : Edges} {v x : Nat} :
    x ∈ sideAt g v ↔ x ∈ vertices g ∧ ¬ Adjoins g v x := by
  simp [sideAt,List.mem_filter,Bool.eq_false_iff,WeightedTwins.adjacent_iff]

theorem mem_outside {g : Edges} {side : List Nat} {x : Nat} :
    x ∈ outside g side ↔ x ∈ vertices g ∧ x ∉ side := by
  simp [outside,List.mem_filter]

private theorem outside_nodup (g : Edges) (side : List Nat) : (outside g side).Nodup :=
  (List.nodup_dedup _).filter _

structure Valid (g : Edges) (side : List Nat) : Prop where
  nonempty : side ≠ []
  nodup : side.Nodup
  active : side ⊆ vertices g
  independent : ∀ e ∈ g, ¬ (e.1 ∈ side ∧ e.2 ∈ side)
  complete : ∀ x ∈ side, ∀ y ∈ outside g side, Adjoins g x y

def noInternal (g : Edges) (side : List Nat) : Bool :=
  g.all fun e => !(side.contains e.1 && side.contains e.2)

def allCross (g : Edges) (side other : List Nat) : Bool :=
  side.all fun x => other.all (adjacent g x)

def checked (g : Edges) (side : List Nat) : Bool :=
  !side.isEmpty && noInternal g side && allCross g side (outside g side)

theorem checked_iff {g : Edges} {side : List Nat} (unique : side.Nodup) (live : side ⊆ vertices g) :
    checked g side = true ↔ Valid g side := by
  simp only [checked,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    noInternal,allCross,List.all_eq_true,WeightedTwins.adjacent_iff]
  constructor
  · rintro ⟨⟨nonempty,noInside⟩,cross⟩
    refine ⟨fun nil => nonempty (List.isEmpty_iff.mpr nil),unique,live,?_,cross⟩
    intro e he both
    exact noInside e he (Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr both.1,List.contains_iff_mem.mpr both.2⟩)
  · intro h
    refine ⟨⟨fun empty => h.nonempty (List.isEmpty_iff.mp empty),?_⟩,h.complete⟩
    intro e he together
    exact h.independent e he ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp together).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp together).2⟩

private theorem no_join_inside {g : Edges} {side : List Nat} (valid : Valid g side)
    {x y : Nat} (hx : x ∈ side) (hy : y ∈ side) : ¬ Adjoins g x y :=
  fun joined => joined.elim (fun mem => valid.independent (x,y) mem ⟨hx,hy⟩)
    (fun mem => valid.independent (y,x) mem ⟨hy,hx⟩)

theorem sideAt_of_valid {g : Edges} {side : List Nat} (valid : Valid g side) {v x : Nat}
    (seed : v ∈ side) : x ∈ sideAt g v ↔ x ∈ side := by
  rw [mem_sideAt]
  exact ⟨fun ⟨live,no⟩ => by
    by_contra missing
    exact no (valid.complete v seed x (mem_outside.mpr ⟨live,missing⟩)),
    fun inside => ⟨valid.active inside,no_join_inside valid seed inside⟩⟩

def trySeed (g : Edges) (v : Nat) : Option (List Nat) :=
  let side := sideAt g v
  if checked g side then some side else none

theorem try_seed_valid {g : Edges} {v : Nat} {side : List Nat} (found : trySeed g v = some side) :
    Valid g side := by
  change (if checked g (sideAt g v) then some (sideAt g v) else none) = some side at found
  split at found
  next passes =>
    obtain rfl := Option.some.inj found.symm
    exact (checked_iff ((List.nodup_dedup _).filter _) (fun _ hx => (mem_sideAt.mp hx).1)).mp passes
  next => contradiction

theorem try_seed_from_side {g : Edges} {side : List Nat} (valid : Valid g side) {v : Nat} (seed : v ∈ side) :
    trySeed g v = some (sideAt g v) := by
  have mem {x : Nat} : x ∈ sideAt g v ↔ x ∈ side := sideAt_of_valid valid seed
  have new : Valid g (sideAt g v) := by
    refine ⟨fun empty => List.not_mem_nil (empty ▸ mem.mpr seed), (List.nodup_dedup _).filter _,
      fun _ inside => valid.active (mem.mp inside),?_,?_⟩
    · exact fun e he both => valid.independent e he ⟨mem.mp both.1,mem.mp both.2⟩
    · intro x hx y hy
      obtain ⟨live,out⟩ := mem_outside.mp hy
      exact valid.complete x (mem.mp hx) y (mem_outside.mpr ⟨live,fun h => out (mem.mpr h)⟩)
  have good := (checked_iff new.nodup new.active).mpr new
  simp [trySeed,good]

def discover (g : Edges) : Option (List Nat) :=
  (vertices g).findSome? (trySeed g)

theorem discover_valid {g : Edges} {side : List Nat} (found : discover g = some side) : Valid g side := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact try_seed_valid hit

theorem discover_iff (g : Edges) :
    (discover g).isSome = true ↔ ∃ side, Valid g side := by
  constructor
  · rintro found
    obtain ⟨side,eq⟩ := Option.isSome_iff_exists.mp found
    exact ⟨side,discover_valid eq⟩
  · rintro ⟨side,valid⟩
    by_contra missing
    have none : discover g = none := by
      cases value : discover g with
      | none => rfl
      | some s => exact False.elim (missing (by simp [value]))
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil side valid.nonempty
    have absent := List.findSome?_eq_none_iff.mp none v (valid.active hv)
    rw [try_seed_from_side valid hv] at absent
    contradiction

private theorem outside_cover {g : Edges} {side : List Nat} (valid : Valid g side) :
    edgeCover g (outside g side).toFinset := by
  intro e he
  have left := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  have right := vertices_iff.mpr ⟨e,he,.inr rfl⟩
  by_cases picked : e.1 ∈ side
  · exact .inr (List.mem_toFinset.mpr (mem_outside.mpr ⟨right,
      fun both => valid.independent e he ⟨picked,both⟩⟩))
  · exact .inl (List.mem_toFinset.mpr (mem_outside.mpr ⟨left,picked⟩))

theorem omission_forces_outside {g : Edges} {side : List Nat} {s : Finset Nat}
    (valid : Valid g side) (hit : edgeCover g s) {x : Nat} (hx : x ∈ side) (missing : x ∉ s) :
    (outside g side).toFinset ⊆ s := by
  intro y hy
  have cross := valid.complete x hx y (List.mem_toFinset.mp hy)
  exact cross.elim (fun edge => (hit (x,y) edge).resolve_left missing)
    (fun edge => (hit (y,x) edge).resolve_right missing)

def accepted : WeightedQuery := (([],[]),0)

def exteriorCost (q : WeightedQuery) (side : List Nat) : Nat :=
  CoverPlateau.listScore q.1.2 (outside q.1.1 side)

def applySide (q : WeightedQuery) (side : List Nat) : WeightedQuery :=
  if exteriorCost q side ≤ q.2 then accepted else FixedPadding.commitPeel q side

theorem apply_side_exact {q : WeightedQuery} {side : List Nat} (valid : Valid q.1.1 side) :
    weightedWithin (applySide q side) ↔ weightedWithin q := by
  unfold applySide
  split
  next affordable =>
    have cost : exteriorCost q side = CoverPlateau.score q.1.2 (outside q.1.1 side).toFinset :=
      CoverPlateau.listScore_eq _ (outside_nodup ..)
    have trueQuery : weightedWithin accepted :=
      ⟨∅,by simp [accepted,edgeCover],by simp [accepted]⟩
    have paid : CoverPlateau.score q.1.2 (outside q.1.1 side).toFinset ≤ q.2 := cost ▸ affordable
    exact ⟨fun _ => ⟨_,outside_cover valid,paid⟩,fun _ => trueQuery⟩
  next expensive =>
    apply FixedPadding.commitPeel_exact valid.nodup
    intro s hit budget x hx
    by_contra omitted
    have lower := Finset.sum_le_sum_of_subset (f := readWeight q.1.2)
      (omission_forces_outside valid hit (List.mem_toFinset.mp hx) omitted)
    have eq := CoverPlateau.listScore_eq q.1.2 (outside_nodup q.1.1 side)
    exact expensive (eq.trans_le (lower.trans budget))

def reduce (q : WeightedQuery) : Option WeightedQuery :=
  (discover q.1.1).map (applySide q)

theorem reduce_exact {q next : WeightedQuery} (h : reduce q = some next) :
    weightedWithin next ↔ weightedWithin q := by
  cases found : discover q.1.1 with
  | none => simp [reduce,found] at h
  | some side =>
    have eq : applySide q side = next := by simpa [reduce,found] using h
    exact eq ▸ apply_side_exact (discover_valid found)

theorem apply_side_shrinks {q : WeightedQuery} {side : List Nat}
    (valid : Valid q.1.1 side) :
    (vertices (applySide q side).1.1).length < (vertices q.1.1).length ∨
      applySide q side = WeightedTwins.rejected := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil side valid.nonempty
  have live := valid.active hv
  unfold applySide
  split
  · exact .inl (List.length_pos_of_mem live)
  · unfold FixedPadding.commitPeel
    dsimp only
    split
    · apply Or.inl
      have subset : vertices (Pivot.drop q.1.1 side) ⊆ vertices q.1.1 :=
        Pivot.vertices_mono fun _ edge => (Pivot.drop_iff.mp edge).1
      have omits : v ∉ vertices (Pivot.drop q.1.1 side) := by
        rintro inside
        obtain ⟨e,he,eq⟩ := vertices_iff.mp inside
        exact eq.elim (fun same => (Pivot.drop_iff.mp he).2.1 (same ▸ hv))
          (fun same => (Pivot.drop_iff.mp he).2.2 (same ▸ hv))
      have lacks : ¬ vertices q.1.1 ⊆ vertices (Pivot.drop q.1.1 side) := fun inv => omits (inv live)
      have count := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun _ hx => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hx)),
          fun eq => lacks (fun x hx => List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr hx))⟩ :
        (vertices (Pivot.drop q.1.1 side)).toFinset ⊂ (vertices q.1.1).toFinset)
      have length (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
        List.toFinset_card_of_nodup (List.nodup_dedup _)
      simpa only [length] using count
    · exact .inr rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin
