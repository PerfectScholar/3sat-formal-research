import ResidualColourOpenTwinQuotient
import ResidualWideRelativeColourPaddedPivotCut

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent adjacent_iff adjacent_symm Colourable)
open ColourApexFold.OpenTwinQuotient

set_option maxHeartbeats 400000

attribute [local irreducible] collapse padded representative

theorem padded_leaf_adjacent {g : Graph} {r w : Nat} (root : r ∈ roots g) (c : Color) :
    adjacent (padded g) w (copy r true c) = true ↔ ∃ d : Color,w = copy r false d := by
  constructor
  · intro edge
    rcases (ColourApexFold.adjacent_iff ..).mp edge with first | second
    · rcases padded_edge_form first with ⟨s,_,a,b,eq⟩ | ⟨old,_,a,b,eq⟩
      · obtain ⟨hw,hr⟩ := Prod.mk.inj eq
        have same : r = s := (copy_eq.mp hr).1
        subst s
        exact ⟨a,hw⟩
      · exact ((show true ≠ false by decide) (copy_eq.mp (Prod.mk.inj eq).2).2.1).elim
    · rcases padded_edge_form second with ⟨_,_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩ <;>
        exact ((show true ≠ false by decide) (copy_eq.mp (Prod.mk.inj eq).1).2.1).elim
  · rintro ⟨d,rfl⟩
    exact (ColourApexFold.adjacent_iff ..).mpr (Or.inl (private_used root d c))

theorem padded_neighbourhood_class {g : Graph} {r s : Nat} (hr : r ∈ roots g) (hs : s ∈ roots g)
    (p q : Bool) (a b : Color) :
    (∀ w ∈ (padded g).1, adjacent (padded g) (copy r p a) w = adjacent (padded g) (copy s q b) w) ↔ r = s ∧ p = q := by
  have falseClass {u v : Nat} {d e : Color} {leaf : Bool} (root : u ∈ roots g)
      (match_ : ∀ w ∈ (padded g).1, adjacent (padded g) (copy u false d) w = adjacent (padded g) (copy v leaf e) w) :
      v = u ∧ leaf = false := by
    have edge := (padded_leaf_adjacent root (0 : Color)).mpr ⟨d,rfl⟩
    have seen := (match_ (copy u true 0) (vertex_mem root true 0)).symm.trans edge
    obtain ⟨_,eq⟩ := (padded_leaf_adjacent root 0).mp seen
    exact ⟨(copy_eq.mp eq).1,(copy_eq.mp eq).2.1⟩
  constructor
  · intro h
    cases p with
    | false =>
      obtain ⟨rs,side⟩ := falseClass hr h
      exact ⟨rs.symm,side.symm⟩
    | true =>
      cases q with
      | false =>
        obtain ⟨rs,side⟩ := falseClass hs (d := b) (e := a) (leaf := true) (fun w live => (h w live).symm)
        exact ⟨rs,side⟩
      | true =>
        have link := (padded_leaf_adjacent hr a).mpr ⟨0,rfl⟩
        have together := (adjacent_symm (padded g) (copy r true a) (copy r false 0)).trans link
        have near := (h (copy r false 0) (vertex_mem hr false 0)).symm.trans together
        have atLeaf := (adjacent_symm (padded g) (copy r false 0) (copy s true b)).trans near
        obtain ⟨_,eq⟩ := (padded_leaf_adjacent hs b).mp atLeaf
        exact ⟨(copy_eq.mp eq).1,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact fun v _ => padded_copy_neighbours g r p a b v

theorem representative_copy_form {g : Graph} {r : Nat} (hr : r ∈ roots g) (leaf : Bool) (c : Color) :
    ∃ d : Color, representative (padded g) (copy r leaf c) = copy r leaf d := by
  have spec := representative_spec (vertex_mem hr leaf c)
  obtain ⟨s,hs,b,d,eq⟩ := padded_vertex_form spec.1
  have congruent := spec.2
  rw [eq] at congruent
  obtain ⟨rfl,rfl⟩ := (padded_neighbourhood_class hs hr b leaf d c).mp congruent
  exact ⟨d,eq⟩

def keepCore (v : Nat) : Bool := Decidable.decide (6 ≤ v) && Decidable.decide (v % 6 < 3)

def coreName (v : Nat) : Nat := v / 6 - 1

def stripPrivate (g : Graph) : Graph :=
  (((g.1.filter keepCore).map coreName).dedup,
    ((g.2.filter (fun e => keepCore e.1 && keepCore e.2)).map (fun e => (coreName e.1,coreName e.2))).dedup)

def recoverCore (g : Graph) : Graph := stripPrivate (collapse g)

private theorem strip_vertices {g : Graph} {u : Nat} : u ∈ (stripPrivate g).1 ↔
    ∃ v ∈ g.1, keepCore v = true ∧ coreName v = u := by
  change u ∈ ((g.1.filter keepCore).map coreName).dedup ↔ _
  simp only [List.mem_dedup,List.mem_map,List.mem_filter,and_assoc]

private theorem strip_edges {g : Graph} {e : Edge} : e ∈ (stripPrivate g).2 ↔
    ∃ uv ∈ g.2, (keepCore uv.1 && keepCore uv.2) = true ∧ (coreName uv.1,coreName uv.2) = e := by
  change e ∈ ((g.2.filter (fun uv => keepCore uv.1 && keepCore uv.2)).map
    (fun uv => (coreName uv.1,coreName uv.2))).dedup ↔ _
  simp only [List.mem_dedup,List.mem_map,List.mem_filter,and_assoc]

private theorem keep_core_copy (r : Nat) (leaf : Bool) (c : Color) : keepCore (copy r leaf c) = true ↔ 0 < r ∧ leaf = false := by
  cases leaf <;> simp [keepCore,Bool.and_eq_true,copy] <;> omega

private theorem core_name_copy (r : Nat) (leaf : Bool) (c : Color) : coreName (copy r leaf c) = r-1 := by
  cases leaf <;> simp [coreName,copy] <;> omega

private theorem root_to_old {g : Graph} {r : Nat} (inRoots : r ∈ roots g) (positive : 0 < r) : r-1 ∈ g.1 := by
  rcases List.mem_cons.mp inRoots with zero | used
  · omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact hv

theorem recovered_core_vertices {g : Graph} {u : Nat} : u ∈ (recoverCore (padded g)).1 ↔ u ∈ g.1 := by
  rw [recoverCore,strip_vertices]
  constructor
  · rintro ⟨v,inside,check,rfl⟩
    obtain ⟨r,hr,b,c,rfl⟩ := padded_vertex_form (collapsed_vertices.mp inside).1
    rw [core_name_copy]
    exact root_to_old hr ((keep_core_copy r b c).mp check).1
  · intro hu
    have root : u+1 ∈ roots g := List.mem_cons_of_mem _ (List.mem_map_of_mem hu)
    let v := representative (padded g) (copy (u+1) false 0)
    have inside : v ∈ (collapse (padded g)).1 := representative_survives (vertex_mem root false 0)
    obtain ⟨c,eq⟩ := representative_copy_form root false 0
    have keep : keepCore v = true := by
      change keepCore (representative (padded g) (copy (u+1) false 0)) = true
      rw [eq,keep_core_copy]
      exact ⟨by omega,rfl⟩
    have decode : coreName v = u := by
      change coreName (representative (padded g) (copy (u+1) false 0)) = u
      rw [eq,core_name_copy]
      omega
    exact ⟨v,inside,keep,decode⟩

private theorem mapped_copy_core {g : Graph} {r : Nat} (hr : r ∈ roots g) (p : Bool) (c : Color) :
    (keepCore (representative (padded g) (copy r p c)) = true ↔ 0 < r ∧ p = false) ∧
      coreName (representative (padded g) (copy r p c)) = r-1 := by
  obtain ⟨d,eq⟩ := representative_copy_form hr p c
  rw [eq]
  exact ⟨keep_core_copy r p d,core_name_copy r p d⟩

theorem recovered_core_edges {g : Graph} (hScope : ColourApexFold.PairQuotient.ScopedEdges g) {e : Edge} :
    e ∈ (recoverCore (padded g)).2 ↔ e ∈ g.2 := by
  rw [recoverCore,strip_edges]
  constructor
  · rintro ⟨edge,live,kept,rfl⟩
    rw [collapsed_edges (padded_scoped hScope)] at live
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp live)
    have right := (Bool.and_eq_true_iff.mp kept).2
    rcases padded_edge_form ho with ⟨r,hr,c,d,rfl⟩ | ⟨uv,hu,c,d,rfl⟩
    · exact ((show true ≠ false by decide) ((mapped_copy_core hr true d).1.mp right).2).elim
    · obtain ⟨u,v⟩ := hScope uv hu
      have inU : uv.1+1 ∈ roots g := List.mem_cons_of_mem _ (List.mem_map_of_mem u)
      have inV : uv.2+1 ∈ roots g := List.mem_cons_of_mem _ (List.mem_map_of_mem v)
      rw [(mapped_copy_core inU false c).2,(mapped_copy_core inV false d).2]
      simpa only [Nat.add_sub_cancel,Prod.eta] using hu
  · intro he
    obtain ⟨u,v⟩ := hScope e he
    have inU : e.1+1 ∈ roots g := List.mem_cons_of_mem _ (List.mem_map_of_mem u)
    have inV : e.2+1 ∈ roots g := List.mem_cons_of_mem _ (List.mem_map_of_mem v)
    let a := representative (padded g) (copy (e.1+1) false 0)
    let b := representative (padded g) (copy (e.2+1) false 0)
    have present : (a,b) ∈ (collapse (padded g)).2 := by
      rw [collapsed_edges (padded_scoped hScope)]
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨_,public_used he 0 0,rfl⟩)
    have keep : keepCore a && keepCore b = true := Bool.and_eq_true_iff.mpr
      ⟨(mapped_copy_core inU false 0).1.mpr ⟨by omega,rfl⟩,(mapped_copy_core inV false 0).1.mpr ⟨by omega,rfl⟩⟩
    refine ⟨(a,b),present,keep,?_⟩
    change (coreName a,coreName b) = e
    exact Prod.ext ((mapped_copy_core inU false 0).2.trans (Nat.add_sub_cancel ..))
      ((mapped_copy_core inV false 0).2.trans (Nat.add_sub_cancel ..))

theorem recovered_core_exact {g : Graph} (hScope : ColourApexFold.PairQuotient.ScopedEdges g) (k : Nat) :
    Colourable (recoverCore (padded g)) k ↔ Colourable g k := by
  apply exists_congr
  intro paint
  unfold ColourApexFold.Proper
  simp only [recovered_core_vertices,ColourApexFold.adjacent_iff,recovered_core_edges hScope]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
