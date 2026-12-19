import ResidualNAEEqualityPorts
import ResidualHornPairAllDepthMinimal

namespace CanonicalResidual.NAE

open Cslib.Logic.PL

abbrev Rows := List (List Nat)
abbrev Wire := Nat × Nat

def edgesOf (rows : Rows) : Hypergraph := (rows.map List.toFinset).toFinset

theorem mem_edgesOf {rs : Rows} {e : Finset Nat} :
    e ∈ edgesOf rs ↔ ∃ r ∈ rs, r.toFinset = e := by
  simp [edgesOf]

theorem edgesOf_append (xs ys : Rows) : edgesOf (xs ++ ys) = edgesOf xs ∪ edgesOf ys := by
  simp [edgesOf]

def renameEdges (es : Hypergraph) (fn : Nat → Nat) : Hypergraph := es.image (·.image fn)

private theorem toFinset_map_names (r : List Nat) (fn : Nat → Nat) :
    (r.map fn).toFinset = r.toFinset.image fn := by
  ext v
  simp [List.mem_map,Finset.mem_image]

theorem edgesOf_rename (rs : Rows) (fn : Nat → Nat) :
    edgesOf (rs.map (List.map fn)) = renameEdges (edgesOf rs) fn := by
  ext e
  simp only [mem_edgesOf,renameEdges,Finset.mem_image,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,equal⟩
    exact ⟨r.toFinset,⟨r,hr,rfl⟩,(toFinset_map_names r fn).symm.trans equal⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rfl⟩ := hq
    exact ⟨r.map fn,⟨r,hr,rfl⟩,toFinset_map_names r fn⟩

private theorem edge_injective {fn : Nat → Nat} (inj : Function.Injective fn) :
    Function.Injective (fun e : Finset Nat => e.image fn) := by
  intro x y eq
  change x.image fn = y.image fn at eq
  ext v
  have test (q : Finset Nat) : fn v ∈ q.image fn ↔ v ∈ q := by
    simp [Finset.mem_image,inj.eq_iff]
  rw [← test x,← test y,eq]

theorem rename_erase {fn : Nat → Nat} (inj : Function.Injective fn) (es : Hypergraph) (e : Finset Nat) :
    renameEdges (es.erase e) fn = (renameEdges es fn).erase (e.image fn) := by
  ext r
  simp only [renameEdges,Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨x,⟨ne,hx⟩,rfl⟩
    exact ⟨fun same => ne (edge_injective inj same),x,hx,rfl⟩
  · rintro ⟨ne,x,hx,rfl⟩
    exact ⟨x,⟨fun same => ne (congrArg (·.image fn) same),hx⟩,rfl⟩

theorem rename_uniform {es : Hypergraph} {fn : Nat → Nat}
    (size : ThreeUniform es) (inj : Function.Injective fn) : ThreeUniform (renameEdges es fn) := by
  intro r hr
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
  rw [Finset.card_image_of_injective _ inj,size e he]

private theorem renamed_union (es : Hypergraph) (fn : Nat → Nat) :
    (renameEdges es fn).biUnion id = (es.biUnion id).image fn := by
  ext v
  constructor
  · intro hv
    obtain ⟨r,hr,seen⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp seen
    exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨e,he,hw⟩,rfl⟩
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e,he,seen⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨e.image fn,Finset.mem_image.mpr ⟨e,he,rfl⟩,
      Finset.mem_image.mpr ⟨w,seen,rfl⟩⟩

theorem rename_expands {es : Hypergraph} {fn : Nat → Nat} {limit : Nat}
    (large : LargeUnions es limit) (inj : Function.Injective fn) :
    LargeUnions (renameEdges es fn) limit := by
  intro t sub live bounded
  let original := es.filter fun r => r.image fn ∈ t
  have same : renameEdges original fn = t := by
    ext r
    constructor
    · intro yes
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp yes
      exact (Finset.mem_filter.mp he).2
    · intro yes
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (sub yes)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,yes⟩,rfl⟩
  have count : t.card = original.card := by
    rw [← same,renameEdges,Finset.card_image_of_injective _ (edge_injective inj)]
  have vertices : (t.biUnion id).card = (original.biUnion id).card := by
    rw [← same,renamed_union,Finset.card_image_of_injective _ inj]
  rw [count,vertices]
  exact large original (Finset.filter_subset ..) (Finset.card_pos.mp (count ▸ Finset.card_pos.mpr live))
    (count ▸ bounded)

theorem renamed_coloring (es : Hypergraph) (fn : Nat → Nat) (a : Nat → Bool) :
    Coloring (renameEdges es fn) a ↔ Coloring es (a ∘ fn) := by
  constructor
  · intro h e he
    obtain ⟨x,hx,y,hy,yes,no⟩ := h (e.image fn) (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨u,hu,v,hv,yes,no⟩
  · intro h r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u,hu,v,hv,yes,no⟩ := h e he
    exact ⟨fn u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,fn v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,yes,no⟩

structure EqualityGadget (limit : Nat) where
  core : Hypergraph
  deleted : Finset Nat
  portA : Nat
  portB : Nat
  rows : Rows
  present : deleted ∈ core
  portA_mem : portA ∈ deleted
  portB_mem : portB ∈ deleted
  apart : portA ≠ portB
  uniform : ThreeUniform core
  expands : LargeUnions core limit
  uncolorable : ¬ ∃ a, Coloring core a
  colorable : ∃ a, Coloring (core.erase deleted) a
  represents : edgesOf rows = core.erase deleted
  rowShape : ∀ r ∈ rows, r.length = 3 ∧ r.Nodup

theorem exists_equalityGadget {edges : Hypergraph} {limit : Nat} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges limit) (no : ¬ ∃ a, Coloring edges a) :
    Nonempty (EqualityGadget limit) := by
  obtain ⟨core,sub,bad,proper⟩ := minimal_noncolorable_subgraph edges no
  have sz : ThreeUniform core := fun e he => uniform e (sub he)
  have live : core.Nonempty := by
    by_contra empty
    exact bad ⟨fun _ => false,by simp [Finset.not_nonempty_iff_eq_empty.mp empty,Coloring]⟩
  obtain ⟨d,hd⟩ := live
  obtain ⟨u,hu,v,hv,sep⟩ := Finset.one_lt_card.mp (by rw [sz d hd]; decide)
  refine ⟨⟨core,d,u,v,(core.erase d).toList.map Finset.toList,hd,hu,hv,sep,sz,
    (fun t ht live count => expands t (ht.trans sub) live count),bad,proper d hd,?_,?_⟩⟩
  · ext e
    simp [mem_edgesOf,List.mem_map]
  · intro row used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact ⟨Finset.length_toList e ▸ sz e ((Finset.mem_erase.mp (Finset.mem_toList.mp he)).2),
      Finset.nodup_toList e⟩

abbrev WireName := Nat ⊕ (Nat × Nat)

def codeName : WireName → Nat
  | .inl v => 2*v
  | .inr (i,j) => 2*(Nat.pair i j)+1

def rootName (v : Nat) : Nat := codeName (.inl v)
def slotName (i : Nat) : Nat := codeName (.inr (i,0))
def auxName (i v : Nat) : Nat := codeName (.inr (i,v+1))

theorem code_injective : Function.Injective codeName := by
  rintro (a | ⟨i,j⟩) (b | ⟨k,l⟩) eq
  all_goals simp only [codeName] at eq
  · congr 1
    omega
  · omega
  · omega
  · obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair k l by omega)
    rfl

theorem slot_injective : Function.Injective slotName := by
  intro i k eq
  have tag := code_injective eq
  exact (Prod.mk.inj (Sum.inr.inj tag)).1

def wireTag {limit : Nat} (g : EqualityGadget limit) (w : Wire) (v : Nat) : WireName :=
  if v = g.portA then .inl w.2 else if v = g.portB then .inr (w.1,0) else .inr (w.1,v+1)

def placedName {limit : Nat} (g : EqualityGadget limit) (w : Wire) (v : Nat) : Nat :=
  codeName (wireTag g w v)

theorem placed_injective {limit : Nat} (g : EqualityGadget limit) (w : Wire) :
    Function.Injective (placedName g w) := by
  intro x y h
  have tag := code_injective h
  by_cases hx : x = g.portA <;> by_cases hy : y = g.portA <;>
    by_cases kx : x = g.portB <;> by_cases ky : y = g.portB <;>
    simp_all [wireTag]

theorem placed_A {limit : Nat} (g : EqualityGadget limit) (w : Wire) :
    placedName g w g.portA = rootName w.2 := by simp [placedName,wireTag,rootName]

theorem placed_B {limit : Nat} (g : EqualityGadget limit) (w : Wire) :
    placedName g w g.portB = slotName w.1 := by
  simp [placedName,wireTag,slotName,Ne.symm g.apart]

def wireRows {limit : Nat} (g : EqualityGadget limit) (w : Wire) : Rows :=
  g.rows.map (List.map (placedName g w))

theorem wireEdges {limit : Nat} (g : EqualityGadget limit) (w : Wire) :
    edgesOf (wireRows g w) =
      (renameEdges g.core (placedName g w)).erase (g.deleted.image (placedName g w)) := by
  rw [wireRows,edgesOf_rename,g.represents,rename_erase (placed_injective g w)]

theorem wire_coloring {limit : Nat} (g : EqualityGadget limit) (w : Wire) (a : Nat → Bool)
    (h : Coloring (edgesOf (wireRows g w)) a) : a (rootName w.2) = a (slotName w.1) := by
  rw [wireRows,edgesOf_rename,g.represents,renamed_coloring] at h
  obtain result := (removed_ports_models g.uncolorable g.colorable g.portA_mem g.portB_mem
    (a (rootName w.2)) (a (slotName w.1))).mp
    ⟨a ∘ placedName g w,h,by simp [placed_A],by simp [placed_B]⟩
  exact result

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.rename_expands
#print axioms CanonicalResidual.NAE.exists_equalityGadget
#print axioms CanonicalResidual.NAE.wire_coloring
