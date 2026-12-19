import ResidualProbeSharedSeedPairSaturationClones

/-! Identical neighborhood rows can share one decision with their combined weight. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient

open Cslib.Logic.PL Cslib.Complexity
open Pivot (neighbors neighbors_iff)
open DoubleCover.Tie.FixedPoint (Adjoins)

def representative (g : Edges) (x : Nat) : Nat :=
  ((vertices g).find? fun y => neighbors g y == neighbors g x).getD x

theorem representative_row (g : Edges) (x : Nat) :
    neighbors g (representative g x) = neighbors g x := by
  unfold representative
  cases found : (vertices g).find? (fun y => neighbors g y == neighbors g x) with
  | none => rfl
  | some r =>
      exact beq_iff_eq.mp (List.find?_some (p := fun y => neighbors g y == neighbors g x) found)

theorem representative_eq {g : Edges} {x y : Nat} (hx : x ∈ vertices g)
    (rows : neighbors g x = neighbors g y) : representative g x = representative g y := by
  unfold representative
  rw [rows]
  generalize found : (vertices g).find? (fun z => neighbors g z == neighbors g y) = pick
  cases pick with
  | some r => rfl
  | none => exact (List.find?_eq_none.mp found x hx (beq_iff_eq.mpr rows)).elim

theorem representative_iff {g : Edges} {x y : Nat} (hx : x ∈ vertices g) :
    representative g x = representative g y ↔ neighbors g x = neighbors g y := by
  constructor
  · intro eq
    rw [← representative_row g x, ← representative_row g y, eq]
  · exact representative_eq hx

theorem representative_active {g : Edges} {x : Nat} (hx : x ∈ vertices g) :
    representative g x ∈ vertices g := by
  unfold representative
  cases found : (vertices g).find? (fun y => neighbors g y == neighbors g x) with
  | none => exact hx
  | some r => exact List.mem_of_find?_eq_some found

theorem representative_fixed {g : Edges} {x : Nat} (hx : x ∈ vertices g) :
    representative g (representative g x) = representative g x :=
  representative_eq (representative_active hx) (representative_row g x)

def roots (g : Edges) : List Nat := ((vertices g).map (representative g)).dedup

def members (g : Edges) (r : Nat) : List Nat :=
  (vertices g).filter fun x => representative g x == r

theorem mem_roots {g : Edges} {r : Nat} :
    r ∈ roots g ↔ ∃ x ∈ vertices g, representative g x = r := by
  simp [roots]

theorem mem_members {g : Edges} {r x : Nat} :
    x ∈ members g r ↔ x ∈ vertices g ∧ representative g x = r := by
  simp [members]

def quotient (g : Edges) : Edges :=
  (g.map fun e => (representative g e.1, representative g e.2)).dedup

theorem mem_quotient {g : Edges} {f : Nat × Nat} :
    f ∈ quotient g ↔ ∃ e ∈ g, (representative g e.1, representative g e.2) = f := by
  simp [quotient]

theorem complete_between {g : Edges} {a b x y : Nat} (edge : Adjoins g a b)
    (left : representative g x = representative g a)
    (right : representative g y = representative g b) : Adjoins g x y := by
  have rowsX : neighbors g x = neighbors g a := by
    rw [← representative_row g x, ← representative_row g a, left]
  have rowsY : neighbors g y = neighbors g b := by
    rw [← representative_row g y, ← representative_row g b, right]
  have aRow : b ∈ neighbors g a := neighbors_iff.mpr edge
  rw [← rowsX] at aRow
  have bRow : x ∈ neighbors g b := neighbors_iff.mpr (Or.symm (neighbors_iff.mp aRow))
  rw [← rowsY] at bRow
  exact Or.symm (neighbors_iff.mp bRow)

private theorem cover_adjoins {g : Edges} {s : Finset Nat} (hit : edgeCover g s)
    {x y : Nat} (a : Adjoins g x y) : x ∈ s ∨ y ∈ s :=
  a.elim (hit (x,y)) (fun h => Or.symm (hit (y,x) h))

noncomputable def full (g : Edges) (s : Finset Nat) : Finset Nat := by
  classical
  exact (roots g).toFinset.filter fun r => (members g r).toFinset ⊆ s

def lift (g : Edges) (t : Finset Nat) : Finset Nat :=
  t.biUnion fun r => (members g r).toFinset

def liftNames (g : Edges) (t : List Nat) : List Nat :=
  (vertices g).filter fun x => t.contains (representative g x)

theorem liftNames_eq (g : Edges) (t : List Nat) :
    (liftNames g t).toFinset = lift g t.toFinset := by
  ext x
  simp only [liftNames,List.mem_toFinset,List.mem_filter,List.contains_iff_mem,
    lift,Finset.mem_biUnion,mem_members]
  constructor
  · rintro ⟨active,h⟩
    exact ⟨_,h,active,rfl⟩
  · rintro ⟨r,h,active,rfl⟩
    exact ⟨active,h⟩

def weight (g : Edges) (r : Nat) : Nat := (members g r).length

theorem lift_card (g : Edges) (t : Finset Nat) :
    (lift g t).card = ∑ r ∈ t, weight g r := by
  unfold lift
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    exact List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
  · intro r _ s _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have first := (mem_members.mp (List.mem_toFinset.mp hx)).2
    have second := (mem_members.mp (List.mem_toFinset.mp hy)).2
    exact ne (first.symm.trans second)

theorem lift_full_subset (g : Edges) (s : Finset Nat) : lift g (full g s) ⊆ s := by
  intro x hx
  obtain ⟨r,hr,hx⟩ := Finset.mem_biUnion.mp hx
  unfold full at hr
  exact (Finset.mem_filter.mp hr).2 hx

theorem project_cover {g : Edges} {s : Finset Nat} (hit : edgeCover g s) :
    edgeCover (quotient g) (full g s) := by
  classical
  intro f hf
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_quotient.mp hf
  have activeA : a ∈ vertices g := vertices_iff.mpr ⟨(a,b),he,.inl rfl⟩
  have activeB : b ∈ vertices g := vertices_iff.mpr ⟨(a,b),he,.inr rfl⟩
  change representative g a ∈ full g s ∨ representative g b ∈ full g s
  by_cases first : representative g a ∈ full g s
  · exact .inl first
  · have absent : ∃ x ∈ (members g (representative g a)).toFinset, x ∉ s := by
      by_contra! all
      exact first (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (mem_roots.mpr ⟨a,activeA,rfl⟩),all⟩)
    obtain ⟨x,hx,missing⟩ := absent
    right
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_roots.mpr ⟨b,activeB,rfl⟩),?_⟩
    intro y hy
    have left := (mem_members.mp (List.mem_toFinset.mp hx)).2
    have right := (mem_members.mp (List.mem_toFinset.mp hy)).2
    exact (cover_adjoins hit (complete_between (.inl he) left right)).resolve_left missing

theorem lift_cover {g : Edges} {t : Finset Nat} (hit : edgeCover (quotient g) t) :
    edgeCover g (lift g t) := by
  intro e he
  have covered := hit _ (mem_quotient.mpr ⟨e,he,rfl⟩)
  exact covered.imp
    (fun h => Finset.mem_biUnion.mpr ⟨_,h,List.mem_toFinset.mpr
      (mem_members.mpr ⟨vertices_iff.mpr ⟨e,he,.inl rfl⟩,rfl⟩)⟩)
    (fun h => Finset.mem_biUnion.mpr ⟨_,h,List.mem_toFinset.mpr
      (mem_members.mpr ⟨vertices_iff.mpr ⟨e,he,.inr rfl⟩,rfl⟩)⟩)

def weights (g : Edges) : Edges := (roots g).map fun r => (r, weight g r)

def readWeight (table : Edges) (x : Nat) : Nat :=
  (((table.find? fun p => p.1 == x).map Prod.snd).getD 0)

theorem readWeight_eq (g : Edges) (r : Nat) : readWeight (weights g) r = weight g r := by
  unfold readWeight
  cases found : (weights g).find? (fun p => p.1 == r) with
  | some row =>
      have hr : row.1 = r :=
        beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == r) found)
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      simp_all
  | none =>
      have missing : r ∉ roots g := fun h => List.find?_eq_none.mp found (r,weight g r)
        (List.mem_map.mpr ⟨r,h,rfl⟩) (by simp)
      have empty : members g r = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        missing (mem_roots.mpr ⟨x,(mem_members.mp hx).1,(mem_members.mp hx).2⟩)
      simp [weight,empty]

abbrev WeightedQuery := (Edges × Edges) × Nat

def weightedWithin (q : WeightedQuery) : Prop :=
  ∃ t : Finset Nat, edgeCover q.1.1 t ∧ (∑ r ∈ t, readWeight q.1.2 r) ≤ q.2

def compress (q : Edges × Nat) : WeightedQuery := ((quotient q.1, weights q.1), q.2)

theorem compress_exact (q : Edges × Nat) :
    weightedWithin (compress q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨t,hit,lim⟩
    refine ⟨lift q.1 t,lift_cover hit,?_⟩
    simpa only [compress,readWeight_eq,lift_card] using lim
  · rintro ⟨s,hit,lim⟩
    refine ⟨full q.1 s,project_cover hit,?_⟩
    have bound := (Finset.card_le_card (lift_full_subset q.1 s)).trans lim
    simpa only [compress,readWeight_eq,lift_card] using bound

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient
