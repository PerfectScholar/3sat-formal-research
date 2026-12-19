import ResidualColourPaletteBoundaryEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open PalettePaths (slots)
open CrownSideRepair (boundary mem_boundary)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open SAT (paletteVertex literalVertex gadgetVertex)

def compactInput (f : CNF Nat) : Input :=
  (compactAttack f,(paletteVertex 0,paletteVertex 1,paletteVertex 2))

namespace CompactGeometry

private def tag (x : Nat) : Nat := x.unpair.1
def clauseOwner (x : Nat) : Nat := x.unpair.2.unpair.1

@[simp] private theorem palette_tag (c : Nat) : tag (paletteVertex c) = 0 := by simp [tag,paletteVertex]
@[simp] private theorem literal_tag (f : CNF Nat) (l : Literal Nat) : tag (literalVertex f l) = 1 := by
  simp [tag,literalVertex]
@[simp] private theorem gadget_tag (i j r : Nat) : tag (gadgetVertex i j r) = 2 := by simp [tag,gadgetVertex]
@[simp] theorem gadget_owner (i j r : Nat) : clauseOwner (gadgetVertex i j r) = i := by
  simp [clauseOwner,gadgetVertex]

private theorem palette_literal_ne (f : CNF Nat) (a : Nat) (l : Literal Nat) :
    paletteVertex a ≠ literalVertex f l :=
  fun eq => (by decide : (0 : Nat) ≠ 1) (by simpa using congrArg tag eq)

private theorem palette_gadget_ne (a i j r : Nat) : paletteVertex a ≠ gadgetVertex i j r :=
  fun eq => (by decide : (0 : Nat) ≠ 2) (by simpa using congrArg tag eq)

private theorem literal_gadget_ne (f : CNF Nat) (l : Literal Nat) (i j r : Nat) :
    literalVertex f l ≠ gadgetVertex i j r :=
  fun eq => (by decide : (1 : Nat) ≠ 2) (by simpa using congrArg tag eq)

private theorem source_loopless {f : CNF Nat} {e : Edge} (he : e ∈ SAT.coloringEdges f) : e.1 ≠ e.2 := by
  simp only [SAT.coloringEdges,SAT.clauseEdges,SAT.stageEdges,SAT.variableEdges,List.mem_append,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (h | ⟨x,_,h⟩) | ⟨⟨c,i⟩,_,h | ⟨⟨l,j⟩,_,h⟩⟩
  · rcases h with rfl | rfl | rfl <;> decide
  · rcases h with rfl | rfl | rfl <;> simp [paletteVertex,literalVertex,Nat.pair_eq_pair]
  · rcases h with rfl | rfl | rfl | rfl <;> simp [paletteVertex,gadgetVertex,Nat.pair_eq_pair]
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [gadgetVertex,literalVertex,Nat.pair_eq_pair]

theorem compact_edge {f : CNF Nat} {e : Edge} : e ∈ (compactAttack f).2 ↔ e ∈ SAT.coloringEdges f := by
  constructor
  · exact fun he => (List.mem_filter.mp he).1
  · intro he
    have a : e.1 ∈ (SAT.toThreeColoring f).vertices := List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩
    have b : e.2 ∈ (SAT.toThreeColoring f).vertices := List.mem_flatMap.mpr
      ⟨e,he,List.mem_cons_of_mem _ List.mem_cons_self⟩
    exact List.mem_filter.mpr ⟨he,by simp [SquareParityPadding.keep,a,b,source_loopless he]⟩

theorem compact_adjacency {f : CNF Nat} {x y : Nat} :
    adjacent (compactAttack f) x y = true ↔ (x,y) ∈ SAT.coloringEdges f ∨ (y,x) ∈ SAT.coloringEdges f :=
  adjacent_iff.trans (or_congr compact_edge compact_edge)

private theorem source_palette_live (f : CNF Nat) :
    paletteVertex 0 ∈ (compactAttack f).1 ∧ paletteVertex 1 ∈ (compactAttack f).1 ∧
      paletteVertex 2 ∈ (compactAttack f).1 := by
  have tf : (paletteVertex 0,paletteVertex 1) ∈ SAT.coloringEdges f := by simp [SAT.coloringEdges]
  have fb : (paletteVertex 1,paletteVertex 2) ∈ SAT.coloringEdges f := by simp [SAT.coloringEdges]
  exact ⟨List.mem_flatMap.mpr ⟨_,tf,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_,fb,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_,fb,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem compact_triangle (f : CNF Nat) : Triangle (compactInput f) := by
  obtain ⟨a,b,c⟩ := source_palette_live f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hs
    · exact a
    rcases List.mem_pair.mp hs with rfl | rfl
    · exact b
    · exact c
  · change [paletteVertex 0,paletteVertex 1,paletteVertex 2].Nodup
    decide
  · exact compact_adjacency.mpr (.inl (by simp [compactInput,SAT.coloringEdges]))
  · exact compact_adjacency.mpr (.inr (by simp [compactInput,base,SAT.coloringEdges]))
  · exact compact_adjacency.mpr (.inl (by simp [compactInput,base,SAT.coloringEdges]))

def stageNames (i : Nat) (c : Clause Nat) : List Nat :=
  (List.range c.length).flatMap fun j => [gadgetVertex i (j+1) 0,gadgetVertex i (j+1) 1,gadgetVertex i (j+1) 2]

def clauseNames (i : Nat) (c : Clause Nat) : List Nat := gadgetVertex i 0 2 :: stageNames i c

def insideNames (i : Nat) (c : Clause Nat) : List Nat :=
  (stageNames i c).filter fun x => x != gadgetVertex i c.length 2

def clausePorts (f : CNF Nat) (c : Clause Nat) : List Nat :=
  [paletteVertex 0,paletteVertex 1,paletteVertex 2] ++ c.map (literalVertex f)

private theorem stage_named {i j r : Nat} {c : Clause Nat} (hj : j < c.length) (hr : r ≤ 2) :
    gadgetVertex i (j+1) r ∈ stageNames i c := by
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  interval_cases r <;> simp

private theorem stage_wire_named {i j : Nat} {c : Clause Nat} (hj : j ≤ c.length) :
    gadgetVertex i j 2 ∈ clauseNames i c := by
  cases j with
  | zero => exact List.mem_cons_self
  | succ j => exact List.mem_cons_of_mem _ (stage_named (by omega : j < c.length) (by decide))

private theorem clause_owner {i : Nat} {c : Clause Nat} {x : Nat} (hx : x ∈ clauseNames i c) :
    tag x = 2 ∧ clauseOwner x = i := by
  rcases List.mem_cons.mp hx with rfl | hs
  · simp
  · obtain ⟨j,hj,seen⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl <;> simp

theorem inside_names_bound (i : Nat) (c : Clause Nat) (width : c.length ≤ 3) :
    (insideNames i c).length ≤ 8 := by
  have count : (stageNames i c).length = 3 * c.length := by
    simp [stageNames,List.length_flatMap,Nat.mul_comm]
  by_cases empty : c.length = 0
  · exact (List.length_filter_le ..).trans (by omega)
  · have f : gadgetVertex i c.length 2 ∈ stageNames i c := by
      have live := stage_named (i := i) (c := c) (j := c.length-1) (r := 2) (by omega) (by decide)
      rwa [show c.length - 1 + 1 = c.length by omega] at live
    have removed : (insideNames i c).length < (stageNames i c).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,f,by simp⟩
    omega

theorem raw_cases {f : CNF Nat} {e : Edge} (he : e ∈ SAT.coloringEdges f) :
    (e = (paletteVertex 0,paletteVertex 1) ∨ e = (paletteVertex 1,paletteVertex 2) ∨
      e = (paletteVertex 2,paletteVertex 0)) ∨
    (∃ x ∈ f.vars,e ∈ SAT.variableEdges f x) ∨
    ∃ c i,(c,i) ∈ f.zipIdx ∧ e ∈ SAT.clauseEdges f i c := by
  simp only [SAT.coloringEdges,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (p | ⟨x,hx,part⟩) | ⟨⟨c,i⟩,hc,part⟩
  · exact .inl p
  · exact .inr (.inl ⟨x,hx,part⟩)
  · exact .inr (.inr ⟨c,i,hc,part⟩)

theorem clause_cases {f : CNF Nat} {i : Nat} {c : Clause Nat} {e : Edge}
    (he : e ∈ SAT.clauseEdges f i c) :
    (e = (gadgetVertex i 0 2,paletteVertex 0) ∨ e = (gadgetVertex i 0 2,paletteVertex 2) ∨
      e = (gadgetVertex i c.length 2,paletteVertex 1) ∨ e = (gadgetVertex i c.length 2,paletteVertex 2)) ∨
    ∃ l j,(l,j) ∈ c.zipIdx ∧ e ∈ SAT.stageEdges f i j l := by
  simp only [SAT.clauseEdges,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with pins | ⟨⟨l,j⟩,hl,stage⟩
  · exact .inl pins
  · exact .inr ⟨l,j,hl,stage⟩

private theorem clause_inventories {f : CNF Nat} {i : Nat} {c : Clause Nat} {e : Edge}
    (he : e ∈ SAT.clauseEdges f i c) :
    (e.1 ∈ clauseNames i c ∨ e.1 ∈ clausePorts f c) ∧ (e.2 ∈ clauseNames i c ∨ e.2 ∈ clausePorts f c) := by
  have start : gadgetVertex i 0 2 ∈ clauseNames i c := List.mem_cons_self
  have done : gadgetVertex i c.length 2 ∈ clauseNames i c := stage_wire_named le_rfl
  have zone (a : Nat) (ha : a ∈ ([0,1,2] : List Nat)) : paletteVertex a ∈ clausePorts f c := by
    rcases List.mem_cons.mp ha with rfl | h
    · simp [clausePorts]
    rcases List.mem_pair.mp h with rfl | rfl <;> simp [clausePorts]
  rcases clause_cases he with (rfl | rfl | rfl | rfl) | ⟨l,j,hl,part⟩
  · exact ⟨.inl start,.inr (zone 0 List.mem_cons_self)⟩
  · exact ⟨.inl start,.inr (zone 2 (by simp))⟩
  · exact ⟨.inl done,.inr (zone 1 (by simp))⟩
  · exact ⟨.inl done,.inr (zone 2 (by simp))⟩
  · have h := List.mem_zipIdx_iff_getElem?.mp hl
    have jLt := (List.getElem?_eq_some_iff.mp h).1
    have whole (r : Nat) (hr : r ≤ 2) : gadgetVertex i (j+1) r ∈ clauseNames i c :=
      List.mem_cons_of_mem _ (stage_named jLt hr)
    have endPrev : gadgetVertex i j 2 ∈ clauseNames i c := stage_wire_named (Nat.le_of_lt jLt)
    have lit : literalVertex f l ∈ clausePorts f c :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? h))
    simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inl (whole 0 (by decide)),.inl (whole 1 (by decide))⟩
    · exact ⟨.inl (whole 1 (by decide)),.inl (whole 2 (by decide))⟩
    · exact ⟨.inl (whole 2 (by decide)),.inl (whole 0 (by decide))⟩
    · exact ⟨.inl (whole 0 (by decide)),.inl endPrev⟩
    · exact ⟨.inl (whole 1 (by decide)),.inr lit⟩

theorem clause_insert {f : CNF Nat} {i : Nat} {c : Clause Nat} {e : Edge}
    (hc : (c,i) ∈ f.zipIdx) (he : e ∈ SAT.clauseEdges f i c) : e ∈ SAT.coloringEdges f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c,i),hc,he⟩)

theorem terminal_adjacent {f : CNF Nat} {i : Nat} {c : Clause Nat} (hc : (c,i) ∈ f.zipIdx) :
    adjacent (compactAttack f) (gadgetVertex i 0 2) (paletteVertex 0) = true ∧
    adjacent (compactAttack f) (gadgetVertex i 0 2) (paletteVertex 2) = true ∧
    adjacent (compactAttack f) (gadgetVertex i c.length 2) (paletteVertex 1) = true ∧
    adjacent (compactAttack f) (gadgetVertex i c.length 2) (paletteVertex 2) = true := by
  refine ⟨compact_adjacency.mpr (.inl (clause_insert hc (by simp [SAT.clauseEdges]))),
    compact_adjacency.mpr (.inl (clause_insert hc (by simp [SAT.clauseEdges]))),
    compact_adjacency.mpr (.inl (clause_insert hc (by simp [SAT.clauseEdges]))),
    compact_adjacency.mpr (.inl (clause_insert hc (by simp [SAT.clauseEdges])))⟩

private theorem anchor_fence {f : CNF Nat} {x : Nat} (hx : x ∈ slots (compactInput f).2) :
    fence (compactInput f) x = true := Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hx))

private theorem literal_fence {f : CNF Nat} {l : Literal Nat} (hl : l.1 ∈ f.vars) :
    fence (compactInput f) (literalVertex f l) = true := by
  have edge : (literalVertex f l,paletteVertex 2) ∈ SAT.coloringEdges f := by
    apply List.mem_append_left _
    apply List.mem_append_right _
    refine List.mem_flatMap.mpr ⟨l.1,hl,?_⟩
    rcases l with ⟨v,b⟩
    cases b <;> simp [SAT.variableEdges]
  exact Bool.or_eq_true_iff.mpr (.inr (compact_adjacency.mpr (.inr edge)))

private theorem variable_fences {f : CNF Nat} {x : Nat} {e : Edge} (hx : x ∈ f.vars)
    (he : e ∈ SAT.variableEdges f x) :
    fence (compactInput f) e.1 = true ∧ fence (compactInput f) e.2 = true := by
  have yes := literal_fence (l := (x,true)) hx
  have no := literal_fence (l := (x,false)) hx
  have z := anchor_fence (f := f) (x := paletteVertex 2) (by simp [compactInput,slots])
  simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨yes,no⟩
  · exact ⟨yes,z⟩
  · exact ⟨no,z⟩

private theorem port_fence {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f)
    {x : Nat} (hx : x ∈ clausePorts f c) : fence (compactInput f) x = true := by
  rcases List.mem_append.mp hx with fixed | relevant
  · exact anchor_fence fixed
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp relevant
    exact literal_fence (CNF.mem_vars.mpr ⟨c,hc,l.2,by simpa using hl⟩)

theorem inner_has_owner {f : CNF Nat} {x : Nat} (hx : x ∈ inner (compactInput f)) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ x ∈ clauseNames i c := by
  obtain ⟨live,inside⟩ := mem_inner.mp hx
  have listed : x ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2]) := live
  obtain ⟨e,he,atEnd⟩ := List.mem_flatMap.mp listed
  rcases raw_cases he with corePalette | ⟨u,hu,var⟩ | ⟨c,i,hit,clause⟩
  · rcases corePalette with rfl | rfl | rfl <;> rcases List.mem_pair.mp atEnd with rfl | rfl <;>
      exact (Bool.false_ne_true (inside.symm.trans (anchor_fence (by simp [compactInput,slots])))).elim
  · rcases List.mem_pair.mp atEnd with rfl | rfl
    · exact (Bool.false_ne_true (inside.symm.trans (variable_fences hu var).1)).elim
    · exact (Bool.false_ne_true (inside.symm.trans (variable_fences hu var).2)).elim
  · have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    rcases List.mem_pair.mp atEnd with rfl | rfl
    · exact ⟨c,i,hit,(clause_inventories clause).1.resolve_right (fun port =>
        Bool.false_ne_true (inside.symm.trans (port_fence actual port)))⟩
    · exact ⟨c,i,hit,(clause_inventories clause).2.resolve_right (fun port =>
        Bool.false_ne_true (inside.symm.trans (port_fence actual port)))⟩

theorem inside_named {f : CNF Nat} {x i : Nat} {c : Clause Nat} (hx : x ∈ inner (compactInput f))
    (hc : (c,i) ∈ f.zipIdx) (owned : x ∈ clauseNames i c) : x ∈ insideNames i c := by
  have outside : fence (compactInput f) x ≠ true := fun h => Bool.false_ne_true ((mem_inner.mp hx).2.symm.trans h)
  have start : x ≠ gadgetVertex i 0 2 := fun eq => outside (Bool.or_eq_true_iff.mpr
    (.inr (eq.symm ▸ (adjacent_symm ..).trans (terminal_adjacent hc).2.1)))
  have done : x ≠ gadgetVertex i c.length 2 := fun eq => outside (Bool.or_eq_true_iff.mpr
    (.inr (eq.symm ▸ (adjacent_symm ..).trans (terminal_adjacent hc).2.2.2)))
  exact List.mem_filter.mpr ⟨(List.mem_cons.mp owned).resolve_left start,bne_iff_ne.mpr done⟩

theorem owner_congr {f : CNF Nat} {x i i' : Nat} {c c' : Clause Nat}
    (hc : (c,i) ∈ f.zipIdx) (hc' : (c',i') ∈ f.zipIdx) (a : x ∈ clauseNames i c)
    (b : x ∈ clauseNames i' c') : i = i' ∧ c = c' := by
  have eq := (clause_owner a).2.symm.trans (clause_owner b).2
  subst i'
  exact ⟨rfl,Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp hc).symm.trans (List.mem_zipIdx_iff_getElem?.mp hc'))⟩

theorem owner_adjacent {f : CNF Nat} {i x y : Nat} {c : Clause Nat} (hc : (c,i) ∈ f.zipIdx)
    (inside : x ∈ inner (compactInput f)) (owned : x ∈ clauseNames i c)
    (edge : adjacent (compactAttack f) x y = true) : y ∈ clauseNames i c ∨ y ∈ clausePorts f c := by
  have edge_owner {e : Edge} {a : Nat} (he : e ∈ SAT.coloringEdges f) (ord : e = (x,a) ∨ e = (a,x)) :
      a ∈ clauseNames i c ∨ a ∈ clausePorts f c := by
    have no := (mem_inner.mp inside).2
    rcases raw_cases he with basic | ⟨v,hv,var⟩ | ⟨row,j,atRow,localEdge⟩
    · have ends : e.1 ∈ slots (compactInput f).2 ∧ e.2 ∈ slots (compactInput f).2 := by
        rcases basic with rfl | rfl | rfl <;> simp [compactInput,slots]
      rcases ord with rfl | rfl
      · exact (Bool.false_ne_true (no.symm.trans (anchor_fence ends.1))).elim
      · exact (Bool.false_ne_true (no.symm.trans (anchor_fence ends.2))).elim
    · have ends := variable_fences hv var
      rcases ord with rfl | rfl
      · exact (Bool.false_ne_true (no.symm.trans ends.1)).elim
      · exact (Bool.false_ne_true (no.symm.trans ends.2)).elim
    · obtain ⟨left,right⟩ := clause_inventories localEdge
      have notPort : x ∉ clausePorts f row := fun hx =>
        Bool.false_ne_true (no.symm.trans (port_fence (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp atRow)) hx))
      rcases ord with rfl | rfl
      · obtain ⟨rfl,rfl⟩ := owner_congr hc atRow owned (left.resolve_right notPort)
        exact right
      · obtain ⟨rfl,rfl⟩ := owner_congr hc atRow owned (right.resolve_right notPort)
        exact left
  exact (compact_adjacency.mp edge).elim (fun he => edge_owner (a := y) he (.inl rfl))
    (fun he => edge_owner (a := y) he (.inr rfl))

private theorem terminal_of_base_edge {f : CNF Nat} {x : Nat} (isGate : tag x = 2)
    (edge : adjacent (compactAttack f) x (paletteVertex 2) = true) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ (x = gadgetVertex i 0 2 ∨ x = gadgetVertex i c.length 2) := by
  have classify {e : Edge} (he : e ∈ SAT.coloringEdges f)
      (order : e = (x,paletteVertex 2) ∨ e = (paletteVertex 2,x)) :
      ∃ c i,(c,i) ∈ f.zipIdx ∧ (x = gadgetVertex i 0 2 ∨ x = gadgetVertex i c.length 2) := by
    have endpointTags : (tag e.1 = 2 ∧ tag e.2 = 0) ∨ (tag e.1 = 0 ∧ tag e.2 = 2) := by
      rcases order with rfl | rfl
      · exact .inl ⟨isGate,palette_tag 2⟩
      · exact .inr ⟨palette_tag 2,isGate⟩
    rcases raw_cases he with palette | ⟨a,_,varEdge⟩ | ⟨c,i,hc,clause⟩
    · rcases palette with rfl | rfl | rfl <;> simp at endpointTags
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
      rcases varEdge with rfl | rfl | rfl <;> simp at endpointTags
    · rcases clause_cases clause with pins | ⟨l,j,_,stage⟩
      · have ex : e.1 = x := by
          rcases order with rfl | reversed
          · rfl
          · have impossible : tag e.1 = 2 := by rcases pins with rfl | rfl | rfl | rfl <;> simp
            rw [reversed] at impossible
            simp at impossible
        refine ⟨c,i,hc,?_⟩
        rcases pins with rfl | rfl | rfl | rfl
        · exact .inl ex.symm
        · exact .inl ex.symm
        · exact .inr ex.symm
        · exact .inr ex.symm
      · simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
        rcases stage with rfl | rfl | rfl | rfl | rfl <;> simp at endpointTags
  exact (compact_adjacency.mp edge).elim (fun he => classify he (.inl rfl)) (fun he => classify he (.inr rfl))

private theorem palette_pins {f : CNF Nat} {x : Nat} (hx : x ∈ slots (compactInput f).2) :
    pinned (compactInput f) x ≠ none := by
  rcases List.mem_cons.mp hx with rfl | h
  · simp [pinned,compactInput]
  rcases List.mem_pair.mp h with rfl | rfl <;>
    simp [pinned,compactInput,base,paletteVertex,Nat.pair_eq_pair]

theorem outer_gate_pinned {f : CNF Nat} {i x : Nat} {c : Clause Nat} (named : x ∈ clauseNames i c)
    (out : x ∈ outer (compactInput f)) : pinned (compactInput f) x ≠ none := by
  have isGate := (clause_owner named).1
  have noPalette {b : Nat} : x ≠ paletteVertex b := by
    intro same
    rw [same] at isGate
    simp at isGate
  have away : x ∉ slots (compactInput f).2 := by
    simp [compactInput,slots,noPalette (b := 0),noPalette (b := 1),noPalette (b := 2)]
  have edge : adjacent (compactAttack f) (paletteVertex 2) x = true :=
    (Bool.or_eq_true_iff.mp (mem_outer.mp out).2).resolve_left (fun h => away (List.contains_iff_mem.mp h))
  obtain ⟨piece,j,hj,rfl | rfl⟩ := terminal_of_base_edge (f := f) isGate ((adjacent_symm ..).trans edge)
  · have hit : adjacent (compactAttack f) (gadgetVertex j 0 2) (paletteVertex 0) = true :=
      (terminal_adjacent hj).1
    simp [pinned,compactInput,base,noPalette,hit]
  · have hit : adjacent (compactAttack f) (gadgetVertex j piece.length 2) (paletteVertex 1) = true :=
      (terminal_adjacent hj).2.2.1
    simp only [pinned,compactInput,base,beq_iff_eq,noPalette,ite_false,hit,ite_true]
    split <;> decide

set_option maxHeartbeats 600000 in
attribute [local irreducible] compactAttack in
theorem compact_piece_has_owner {f : CNF Nat} {r : List Nat} (hr : r ∈ pieces (compactInput f)) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ r ⊆ clauseNames i c ∧ r ⊆ insideNames i c ∧
      free (compactInput f) (boundary (compactAttack f) r) ⊆ c.map (literalVertex f) := by
  obtain ⟨seed,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨c,i,hc,owned⟩ := inner_has_owner hs
  have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)
  have group : piece (compactInput f) seed ⊆ clauseNames i c := by
    intro x hx
    have path := (piece_member.mp hx).2
    clear hx
    have scope : PairQuotient.ScopedEdges (hidden (compactInput f)) := OnePortPeel.induced_scope _ _
    induction path with
    | refl => exact owned
    | @tail a b _ arc ih =>
      have both : a ∈ inner (compactInput f) ∧ b ∈ inner (compactInput f) :=
        arc.elim (fun e => scope _ e) (fun e => (scope _ e).symm)
      have edge : adjacent (compactAttack f) a b = true :=
        (induced_adjacent (g := (compactInput f).1) both.1 both.2).symm.trans (adjacent_iff.mpr arc)
      exact (owner_adjacent hc both.1 ih edge).resolve_right (fun port =>
        Bool.false_ne_true ((mem_inner.mp both.2).2.symm.trans (port_fence actual port)))
  refine ⟨c,i,hc,group,(fun _ h => inside_named (piece_member.mp h).1 hc (group h)),?_⟩
  intro y hy
  obtain ⟨hb,unforced⟩ := mem_free.mp hy
  have exterior := boundary_is_outer hr hb
  obtain ⟨_,_,x,hx,hit⟩ := mem_boundary.mp hb
  have near : adjacent (compactAttack f) x y = true := (adjacent_symm (compactAttack f) x y).trans hit
  rcases owner_adjacent hc (piece_member.mp hx).1 (group hx) near with same | port
  · exact (outer_gate_pinned same exterior unforced).elim
  · exact (List.mem_append.mp port).resolve_left (fun fixed => palette_pins fixed unforced)

set_option maxHeartbeats 600000 in
attribute [local irreducible] compactAttack in
theorem compact_capacity {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) {r : List Nat}
    (hr : r ∈ pieces (compactInput f)) : capacity 8 3 (compactInput f) r = true := by
  obtain ⟨c,i,hc,_,inside,atBorder⟩ := compact_piece_has_owner hr
  have size := width c (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc))
  have unique : r.Nodup := by
    obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    rw [piece_eq_component]
    exact (((List.nodup_dedup _).filter _).filter _)
  have distinct : (free (compactInput f) (boundary (compactAttack f) r)).Nodup :=
    (List.nodup_dedup _).filter _
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true
    ((unique.length_le_of_subset inside).trans (inside_names_bound i c size)),?_⟩
  exact decide_eq_true ((distinct.length_le_of_subset atBorder).trans (by simpa only [List.length_map] using size))

theorem compact_discovers {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∃ summary,discover 8 3 (compactAttack f) = some summary :=
  discover_complete (compact_triangle f) (fun _ => compact_capacity width)

theorem stage_insert {f : CNF Nat} {i j : Nat} {c : Clause Nat} {l : Literal Nat} {e : Edge}
    (hc : (c,i) ∈ f.zipIdx) (hl : (l,j) ∈ c.zipIdx) (he : e ∈ SAT.stageEdges f i j l) :
    e ∈ SAT.coloringEdges f :=
  clause_insert hc (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(l,j),hl,he⟩))

theorem compact_endpoints {f : CNF Nat} {e : Edge} (he : e ∈ SAT.coloringEdges f) :
    e.1 ∈ (compactAttack f).1 ∧ e.2 ∈ (compactAttack f).1 :=
  ⟨List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨e,he,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem live_stage_inner {f : CNF Nat} {c : Clause Nat} {i j r : Nat}
    (hc : (c,i) ∈ f.zipIdx) (hj : j < c.length) (hr : r ≤ 2)
    (internal : r ≠ 2 ∨ j+1 < c.length) :
    gadgetVertex i (j+1) r ∈ inner (compactInput f) := by
  let x := gadgetVertex i (j+1) r
  have hl : (c[j],j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj])
  have present : x ∈ (compactAttack f).1 := by
    dsimp only [x]
    have cycle (a b : Nat) (hit : (gadgetVertex i (j+1) a,gadgetVertex i (j+1) b) ∈
        SAT.stageEdges f i j c[j]) :=
      (compact_endpoints (stage_insert hc hl hit)).1
    interval_cases r
    · exact cycle 0 1 (by simp [SAT.stageEdges])
    · exact cycle 1 2 (by simp [SAT.stageEdges])
    · exact cycle 2 0 (by simp [SAT.stageEdges])
  apply mem_inner.mpr
  refine ⟨present,Bool.eq_false_iff.mpr ?_⟩
  intro fenceHit
  have away (a : Nat) : x ≠ paletteVertex a := (palette_gadget_ne a i (j+1) r).symm
  have noSlot : x ∉ slots (compactInput f).2 := by simp [compactInput,slots,away]
  have edge : adjacent (compactAttack f) x (paletteVertex 2) = true :=
    (adjacent_symm ..).trans ((Bool.or_eq_true_iff.mp fenceHit).resolve_left
      (fun hit => noSlot (List.contains_iff_mem.mp hit)))
  obtain ⟨d,k,hd,terminal⟩ := terminal_of_base_edge (f := f) (show tag x = 2 from gadget_tag ..) edge
  have eqIndex : k = i := by
    rcases terminal with h | h <;> simpa [x] using (congrArg clauseOwner h).symm
  subst k
  have cd : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
  have dd : f[i]? = some d := List.mem_zipIdx_iff_getElem?.mp hd
  have same := Option.some.inj (cd.symm.trans dd)
  subst d
  rcases terminal with h | h
  · simp [x,gadgetVertex,Nat.pair_eq_pair] at h
  · have h' : j+1 = c.length ∧ r = 2 := by simpa [x,gadgetVertex,Nat.pair_eq_pair] using h
    exact internal.elim (fun off => off h'.2) (fun small => (Nat.ne_of_lt small) h'.1)

theorem piece_follow {p : Input} {root x y : Nat} (hx : x ∈ piece p root)
    (hy : y ∈ inner p) (edge : adjacent p.1 x y = true) : y ∈ piece p root := by
  obtain ⟨inside,path⟩ := piece_member.mp hx
  exact piece_member.mpr ⟨hy,path.tail (adjacent_iff.mp ((induced_adjacent inside hy).trans edge))⟩

def clausePiece (f : CNF Nat) (i : Nat) : List Nat := piece (compactInput f) (gadgetVertex i 1 0)

theorem left_stage_in_piece {f : CNF Nat} {c : Clause Nat} {i : Nat}
    (hc : (c,i) ∈ f.zipIdx) (j : Nat) (hj : j < c.length) :
    gadgetVertex i (j+1) 0 ∈ clausePiece f i := by
  induction j with
  | zero => exact piece_root (live_stage_inner hc hj (by decide) (.inl (by decide)))
  | succ j ih =>
    have old : j < c.length := by omega
    have left := ih old
    have hl : (c[j],j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [old])
    have next : (c[j+1],j+1) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj])
    have output := piece_follow left (live_stage_inner hc old (r := 2) (by decide) (.inr hj))
      (compact_adjacency.mpr (.inr (stage_insert hc hl (by simp [SAT.stageEdges]))))
    exact piece_follow output (live_stage_inner hc hj (by decide) (.inl (by decide)))
      (compact_adjacency.mpr (.inr (stage_insert hc next (by simp [SAT.stageEdges]))))

theorem literal_unpinned (f : CNF Nat) (l : Literal Nat) :
    pinned (compactInput f) (literalVertex f l) = none := by
  have noEdge (n : Nat) (hn : n ≠ 2) : adjacent (compactAttack f) (literalVertex f l) (paletteVertex n) = false := by
    apply Bool.eq_false_iff.mpr
    have exclude {e : Edge} (he : e ∈ SAT.coloringEdges f)
        (first : tag e.1 = 1 ∧ e.2 = paletteVertex n ∨ tag e.2 = 1 ∧ e.1 = paletteVertex n) : False := by
      rcases raw_cases he with fixed | ⟨x,_,varEdge⟩ | ⟨c,i,_,clauseEdge⟩
      · rcases fixed with rfl | rfl | rfl <;> simp at first
      · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
        rcases varEdge with rfl | rfl | rfl <;>
          simp [literalVertex,paletteVertex,Nat.pair_eq_pair,hn.symm] at first
      · rcases clause_cases clauseEdge with pins | ⟨u,j,_,stage⟩
        · rcases pins with rfl | rfl | rfl | rfl <;> simp at first
        · simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
          rcases stage with rfl | rfl | rfl | rfl | rfl <;>
            simp [tag,gadgetVertex,paletteVertex,Nat.pair_eq_pair] at first
    intro yes
    rcases compact_adjacency.mp yes with forward | back
    · exact exclude forward (.inl ⟨literal_tag ..,rfl⟩)
    · exact exclude back (.inr ⟨literal_tag ..,rfl⟩)
  have off (n : Nat) : literalVertex f l ≠ paletteVertex n := (palette_literal_ne f n l).symm
  simp [pinned,compactInput,base,off,noEdge 0 (by decide),noEdge 1 (by decide)]

theorem literal_outer {f : CNF Nat} {l : Literal Nat} (hl : l.1 ∈ f.vars) :
    literalVertex f l ∈ outer (compactInput f) := by
  have edge : (literalVertex f l,paletteVertex 2) ∈ SAT.coloringEdges f := by
    apply List.mem_append_left _
    apply List.mem_append_right _
    refine List.mem_flatMap.mpr ⟨l.1,hl,?_⟩
    rcases l with ⟨v,b⟩
    cases b <;> simp [SAT.variableEdges]
  exact mem_outer.mpr ⟨(compact_endpoints edge).1,literal_fence hl⟩

theorem outer_free_live_literal {f : CNF Nat} {x : Nat} (hx : x ∈ outer (compactInput f))
    (freePin : pinned (compactInput f) x = none) : ∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = literalVertex f l := by
  have noSlot : x ∉ slots (compactInput f).2 := fun yes => palette_pins yes freePin
  have live : x ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2]) := (mem_outer.mp hx).1
  obtain ⟨e,he,seen⟩ := List.mem_flatMap.mp live
  have port {c : Clause Nat} (hc : c ∈ f) (h : x ∈ clausePorts f c) :
      ∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = literalVertex f l := by
    obtain ⟨l,hl,same⟩ := List.mem_map.mp ((List.mem_append.mp h).resolve_left noSlot)
    exact ⟨l,CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩,same.symm⟩
  rcases raw_cases he with palette | ⟨v,hv,varEdge⟩ | ⟨c,i,hc,clauseEdge⟩
  · rcases palette with rfl | rfl | rfl <;> rcases List.mem_pair.mp seen with rfl | rfl <;>
      exact (noSlot (by simp [compactInput,slots])).elim
  · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
    rcases varEdge with rfl | rfl | rfl <;> rcases List.mem_pair.mp seen with rfl | rfl
    · exact ⟨(v,true),hv,rfl⟩
    · exact ⟨(v,false),hv,rfl⟩
    · exact ⟨(v,true),hv,rfl⟩
    · exact (noSlot (by simp [compactInput,slots])).elim
    · exact ⟨(v,false),hv,rfl⟩
    · exact (noSlot (by simp [compactInput,slots])).elim
  · have ends := clause_inventories clauseEdge
    have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)
    rcases List.mem_pair.mp seen with rfl | rfl
    · exact port actual (ends.1.resolve_left (fun owned => outer_gate_pinned owned hx freePin))
    · exact port actual (ends.2.resolve_left (fun owned => outer_gate_pinned owned hx freePin))

theorem outer_free_literal {f : CNF Nat} {x : Nat} (hx : x ∈ outer (compactInput f))
    (freePin : pinned (compactInput f) x = none) : ∃ l : Literal Nat,x = literalVertex f l := by
  obtain ⟨l,_,eq⟩ := outer_free_live_literal hx freePin
  exact ⟨l,eq⟩

theorem clause_piece_live {f : CNF Nat} {c : Clause Nat} {i : Nat}
    (hc : (c,i) ∈ f.zipIdx) (nonempty : 0 < c.length) : clausePiece f i ∈ pieces (compactInput f) :=
  component_is_piece (live_stage_inner hc (j := 0) nonempty (by decide) (.inl (by decide)))

set_option maxHeartbeats 800000 in
attribute [local irreducible] compactAttack in
theorem clause_piece_free {f : CNF Nat} {c : Clause Nat} {i : Nat}
    (hc : (c,i) ∈ f.zipIdx) (nonempty : 0 < c.length) (x : Nat) :
    x ∈ free (compactInput f) (boundary (compactAttack f) (clausePiece f i)) ↔
      x ∈ c.map (literalVertex f) := by
  have root := left_stage_in_piece hc 0 nonempty
  obtain ⟨d,k,hd,owned,_,upper⟩ := compact_piece_has_owner (clause_piece_live hc nonempty)
  have owner : gadgetVertex i 1 0 ∈ clauseNames i c :=
    List.mem_cons_of_mem _ (stage_named (j := 0) nonempty (by decide))
  obtain ⟨rfl,rfl⟩ := owner_congr hc hd owner (owned root)
  refine ⟨fun h => upper h,?_⟩
  rintro hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,same⟩ := List.getElem_of_mem hl
  have atIndex : (l,j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj,same])
  have left := left_stage_in_piece hc j hj
  have right := piece_follow left (live_stage_inner hc hj (r := 1) (by decide) (.inl (by decide)))
    (compact_adjacency.mpr (.inl (stage_insert hc atIndex (by simp [SAT.stageEdges]))))
  have link : (gadgetVertex i (j+1) 1,literalVertex f l) ∈ SAT.coloringEdges f :=
    stage_insert hc atIndex (by simp [SAT.stageEdges])
  have outside : literalVertex f l ∉ clausePiece f i := by
    intro wrong
    have tags := (clause_owner (owned wrong)).1
    exact (by decide : (1 : Nat) ≠ 2) ((literal_tag ..).symm.trans tags)
  exact mem_free.mpr ⟨mem_boundary.mpr ⟨(compact_endpoints link).2,outside,_,right,
    compact_adjacency.mpr (.inr link)⟩,literal_unpinned f l⟩

end CompactGeometry
end CanonicalResidual.ColourApexFold.PaletteBoundary
