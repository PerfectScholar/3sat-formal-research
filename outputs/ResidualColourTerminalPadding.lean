import ResidualColourBalancedPortTerminal
import ResidualColourPortPhaseForce

/-! Neutral padding that survives the deletion of any two live vertices. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TwoPortProjection.Discovery (frame mem_available)

def hubs : List Nat := [0,1,2]
def spare : List Nat := [3,4,5]
def name (x : Nat) : Nat := 4*x+6
def cells (x : Nat) : List Nat := [name x+1,name x+2,name x+3]

def bank (g : Graph) : List Nat := spare ++ g.1.flatMap cells
def oldNames (g : Graph) : List Nat := g.1.map name
def oldEdges (g : Graph) : List Edge := g.2.map fun e => (name e.1,name e.2)
def bankEdges (g : Graph) : List Edge := (bank g).flatMap fun v => hubs.map (v,·)
def attachEdges (g : Graph) : List Edge := g.1.flatMap fun v => (cells v).map (name v,·)

def renamed (g : Graph) : Graph := (oldNames g,oldEdges g)

def pad (g : Graph) : Graph :=
  (hubs ++ bank g ++ oldNames g,oldEdges g ++ bankEdges g ++ attachEdges g)

theorem name_injective : Function.Injective name := by
  intro x y h
  unfold name at h
  omega

theorem mem_cells {x v : Nat} : v ∈ cells x ↔ name x < v ∧ v ≤ name x+3 := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem cell_owner {x y v : Nat} (a : v ∈ cells x) (b : v ∈ cells y) : x = y := by
  have p := mem_cells.mp a
  have q := mem_cells.mp b
  unfold name at p q
  omega

theorem mem_hubs {x : Nat} : x ∈ hubs ↔ x < 3 := by
  simp only [hubs,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem mem_spare {x : Nat} : x ∈ spare ↔ 3 ≤ x ∧ x < 6 := by
  simp only [spare,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem mem_bank {g : Graph} {x : Nat} :
    x ∈ bank g ↔ x ∈ spare ∨ ∃ u ∈ g.1,x ∈ cells u := by
  simp only [bank,List.mem_append,List.mem_flatMap]

theorem mem_old_names {g : Graph} {x : Nat} : x ∈ oldNames g ↔ ∃ v ∈ g.1,name v = x :=
  List.mem_map

theorem padded_vertices {g : Graph} {x : Nat} :
    x ∈ (pad g).1 ↔ x ∈ hubs ∨ x ∈ bank g ∨ x ∈ oldNames g := by
  simp only [pad,List.mem_append,or_assoc]

theorem bank_not_hub {g : Graph} {v : Nat} (used : v ∈ bank g) : v ∉ hubs := by
  intro wrong
  have low := mem_hubs.mp wrong
  rcases mem_bank.mp used with extra | ⟨x,_,cell⟩
  · have := (mem_spare.mp extra).1
    omega
  · have h := (mem_cells.mp cell).1
    unfold name at h
    omega

theorem old_not_hub {g : Graph} {v : Nat} (used : v ∈ oldNames g) : v ∉ hubs := by
  rintro wrong
  obtain ⟨x,_,rfl⟩ := mem_old_names.mp used
  have h := mem_hubs.mp wrong
  unfold name at h
  omega

theorem name_not_cell {x y : Nat} : name x ∉ cells y := by
  intro used
  have h := mem_cells.mp used
  unfold name at h
  omega

theorem name_not_bank (g : Graph) (x : Nat) : name x ∉ bank g := by
  rintro used
  rcases mem_bank.mp used with extra | ⟨y,_,yes⟩
  · have small := (mem_spare.mp extra).2
    unfold name at small
    omega
  · exact name_not_cell yes

theorem old_not_bank {g : Graph} {v : Nat} (used : v ∈ oldNames g) : v ∉ bank g := by
  obtain ⟨x,_,rfl⟩ := mem_old_names.mp used
  exact name_not_bank g x

theorem mem_relabel_edges {g : Graph} {x y : Nat} :
    (x,y) ∈ oldEdges g ↔ ∃ a b,(a,b) ∈ g.2 ∧ name a = x ∧ name b = y := by
  constructor
  · intro used
    obtain ⟨⟨a,b⟩,live,eq⟩ := List.mem_map.mp used
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact ⟨a,b,live,left,right⟩
  · rintro ⟨a,b,live,rfl,rfl⟩
    exact List.mem_map_of_mem (f := fun e : Edge => (name e.1,name e.2)) live

theorem mem_bank_edges {g : Graph} {x y : Nat} :
    (x,y) ∈ bankEdges g ↔ x ∈ bank g ∧ y ∈ hubs := by
  constructor
  · intro used
    obtain ⟨c,h,atHub⟩ := List.mem_flatMap.mp used
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp atHub
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨h,hp⟩
  · rintro ⟨xUsed,yHub⟩
    exact List.mem_flatMap.mpr ⟨x,xUsed,List.mem_map_of_mem yHub⟩

theorem mem_attach_edges {g : Graph} {x y : Nat} :
    (x,y) ∈ attachEdges g ↔ ∃ v ∈ g.1,name v = x ∧ y ∈ cells v := by
  constructor
  · intro used
    obtain ⟨v,live,within⟩ := List.mem_flatMap.mp used
    obtain ⟨c,h,eq⟩ := List.mem_map.mp within
    obtain ⟨a,rfl⟩ := Prod.mk.inj eq
    exact ⟨v,live,a,h⟩
  · rintro ⟨v,live,rfl,within⟩
    exact List.mem_flatMap.mpr ⟨v,live,List.mem_map_of_mem within⟩

theorem padded_edges {g : Graph} {x y : Nat} :
    (x,y) ∈ (pad g).2 ↔
      (x,y) ∈ oldEdges g ∨ (x ∈ bank g ∧ y ∈ hubs) ∨ ∃ v ∈ g.1,name v = x ∧ y ∈ cells v := by
  simp only [pad,List.mem_append,mem_bank_edges,mem_attach_edges,or_assoc]

theorem bank_hub_joins {g : Graph} {c h : Nat} (cell : c ∈ bank g) (hub : h ∈ hubs) :
    adjacent (pad g) c h = true :=
  adjacent_iff.mpr (.inl (padded_edges.mpr (.inr (.inl ⟨cell,hub⟩))))

theorem vertex_cell_joins {g : Graph} {v c : Nat} (live : v ∈ g.1) (cell : c ∈ cells v) :
    adjacent (pad g) (name v) c = true :=
  adjacent_iff.mpr (.inl (padded_edges.mpr (.inr (.inr ⟨v,live,rfl,cell⟩))))

theorem cell_in_bank {g : Graph} {v c : Nat} (live : v ∈ g.1) (cell : c ∈ cells v) : c ∈ bank g :=
  mem_bank.mpr (.inr ⟨v,live,cell⟩)

theorem pad_scoped {g : Graph} (scope : PairQuotient.ScopedEdges g) : PairQuotient.ScopedEdges (pad g) := by
  intro ⟨x,y⟩ used
  rcases padded_edges.mp used with old | ⟨bc,bh⟩ | ⟨v,live,rfl,cell⟩
  · obtain ⟨a,b,link,rfl,rfl⟩ := mem_relabel_edges.mp old
    exact ⟨padded_vertices.mpr (.inr (.inr (mem_old_names.mpr ⟨a,(scope (a,b) link).1,rfl⟩))),
      padded_vertices.mpr (.inr (.inr (mem_old_names.mpr ⟨b,(scope (a,b) link).2,rfl⟩)))⟩
  · exact ⟨padded_vertices.mpr (.inr (.inl bc)),padded_vertices.mpr (.inl bh)⟩
  · exact ⟨padded_vertices.mpr (.inr (.inr (mem_old_names.mpr ⟨v,live,rfl⟩))),
      padded_vertices.mpr (.inr (.inl (cell_in_bank live cell)))⟩

theorem pad_loopless {g : Graph} (noLoop : ∀ x ∈ g.1,adjacent g x x = false)
    (scope : PairQuotient.ScopedEdges g) : ∀ x,adjacent (pad g) x x = false := by
  intro x
  apply Bool.eq_false_iff.mpr
  intro edge
  have h : (x,x) ∈ (pad g).2 := (adjacent_iff.mp edge).elim id id
  rcases padded_edges.mp h with old | ⟨a,b⟩ | ⟨v,_,eq,cell⟩
  · obtain ⟨a,b,used,qa,qb⟩ := mem_relabel_edges.mp old
    have same := name_injective (qa.trans qb.symm)
    subst b
    exact Bool.false_ne_true ((noLoop a (scope (a,a) used).1).symm.trans (adjacent_iff.mpr (.inl used)))
  · exact bank_not_hub a b
  · exact name_not_cell (eq.symm ▸ cell)

private theorem triple_survives {xs : List Nat} (unique : xs.Nodup) (plenty : 3 ≤ xs.length) (a b : Nat) :
    ∃ v ∈ xs,v ≠ a ∧ v ≠ b := by
  by_contra absent
  have all : xs ⊆ [a,b] := by
    intro x used
    by_cases xa : x = a
    · exact List.mem_cons.mpr (.inl xa)
    by_cases xb : x = b
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr xb))
    exact (absent ⟨x,used,xa,xb⟩).elim
  have tooSmall := unique.length_le_of_subset all
  simp at tooSmall
  omega

private theorem cells_nodup (x : Nat) : (cells x).Nodup := by
  simp [cells]

set_option maxHeartbeats 800000 in
attribute [local irreducible] pad in
private theorem all_reach_hub (g : Graph) (ports : Edge) :
    ∃ h ∈ (frame (pad g,ports)).1,∀ v ∈ (frame (pad g,ports)).1,
      Merge.Walk (frame (pad g,ports)).2 v h := by
  let off := frame (pad g,ports)
  obtain ⟨h,hub,awayA,awayB⟩ := triple_survives (xs := hubs) (by decide) (by decide) ports.1 ports.2
  have liveH : h ∈ off.1 := (mem_available (q := (pad g,ports))).mpr ⟨padded_vertices.mpr (.inl hub),awayA,awayB⟩
  have arc {x y : Nat} (hx : x ∈ off.1) (hy : y ∈ off.1) (edge : adjacent (pad g) x y = true) :
      Merge.Arc off.2 x y := by
    have e := induced_adjacent (g := pad g) (kept := off.1) hx hy
    exact adjacent_iff.mp (e.trans edge)
  refine ⟨h,liveH,fun v live => ?_⟩
  rcases padded_vertices.mp (mem_available.mp live).1 with vHub | vBank | old
  · obtain ⟨c,spareUsed,cAwayA,cAwayB⟩ := triple_survives (xs := spare)
      (by decide) (by decide) ports.1 ports.2
    have cell : c ∈ bank g := mem_bank.mpr (.inl spareUsed)
    have liveC : c ∈ off.1 := (mem_available (q := (pad g,ports))).mpr ⟨padded_vertices.mpr (.inr (.inl cell)),cAwayA,cAwayB⟩
    exact (Relation.ReflTransGen.single
      (arc live liveC ((adjacent_symm _ _ _).trans (bank_hub_joins cell vHub)))).tail
      (arc liveC liveH (bank_hub_joins cell hub))
  · exact Relation.ReflTransGen.single (arc live liveH (bank_hub_joins vBank hub))
  · obtain ⟨x,used,rfl⟩ := mem_old_names.mp old
    obtain ⟨c,inCell,cAwayA,cAwayB⟩ := triple_survives (xs := cells x) (cells_nodup x)
      (by simp [cells]) ports.1 ports.2
    have cell := cell_in_bank used inCell
    have liveC : c ∈ off.1 := (mem_available (q := (pad g,ports))).mpr ⟨padded_vertices.mpr (.inr (.inl cell)),cAwayA,cAwayB⟩
    exact (Relation.ReflTransGen.single (arc live liveC (vertex_cell_joins used inCell))).tail
      (arc liveC liveH (bank_hub_joins cell hub))

theorem pad_no_pair_split (g : Graph) : BalancedPort.NoPairSplit (pad g) := by
  intro e _ _ _ a left b right
  obtain ⟨s,ss,rfl⟩ := PortPhaseForce.listed_component left
  obtain ⟨t,tt,rfl⟩ := PortPhaseForce.listed_component right
  obtain ⟨h,_,walk⟩ := all_reach_hub g e
  exact (TerminalCut.Ports.flood_same (walk s ss)).trans (TerminalCut.Ports.flood_same (walk t tt)).symm

end CanonicalResidual.ColourApexFold.TerminalPadding
