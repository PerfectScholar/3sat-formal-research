import ResidualColourPaletteBoundaryBaseRigidity
import ResidualColourPaletteBoundaryRailSemantics
import ResidualColourPaletteBoundarySourceGate

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.AnchorRigidity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open SAT (paletteVertex literalVertex gadgetVertex)
open CompactGeometry (raw_cases clause_cases stage_insert compact_endpoints compact_adjacency compact_triangle
  compact_capacity clauseOwner gadget_owner piece_follow clausePiece clause_piece_live clause_piece_free
  terminal_adjacent live_stage_inner left_stage_in_piece literal_unpinned literal_outer)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open PalettePaths (slots AdjacencyImage)
open CrownSideRepair (boundary mem_boundary)
open BaseRigidity (exposed_iff terminal wire_colour_neighbour wire_neighbour_owner compile_shape compile_pullback)
open BoundaryStates (MajorityClosed majority)

set_option maxRecDepth 6000
set_option maxHeartbeats 950000

def PairIs (a b x y : Nat) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private theorem pair_symm {a b x y : Nat} (h : PairIs a b x y) : PairIs a b y x := Or.symm h

private theorem gadget_ne_palette (i j r b : Nat) : gadgetVertex i j r ≠ paletteVertex b := by
  simp [gadgetVertex,paletteVertex,Nat.pair_eq_pair]

private theorem literal_ne_gadget (f : CNF Nat) (l : Literal Nat) (i j r : Nat) :
    literalVertex f l ≠ gadgetVertex i j r := by simp [literalVertex,gadgetVertex,Nat.pair_eq_pair]

private theorem literal_ne_palette (f : CNF Nat) (l : Literal Nat) (b : Nat) :
    literalVertex f l ≠ paletteVertex b := by simp [literalVertex,paletteVertex,Nat.pair_eq_pair]

private theorem literal_inj {f : CNF Nat} {l r : Literal Nat} (hl : l.1 ∈ f.vars)
    (same : literalVertex f l = literalVertex f r) : l = r := by
  rcases l with ⟨x,c⟩
  rcases r with ⟨y,d⟩
  simp only [literalVertex,Nat.pair_eq_pair,true_and] at same
  have xeq : x = y := (List.idxOf_inj hl).mp same.1
  have sign : c = d := by cases c <;> cases d <;> simp_all
  simp [xeq,sign]

private theorem inner_not_outer {p : Input} {x : Nat} (hi : x ∈ inner p) (ho : x ∈ outer p) : False :=
  Bool.false_ne_true ((mem_inner.mp hi).2.symm.trans (mem_outer.mp ho).2)

private theorem base_neighbour_outer {f : CNF Nat} {x : Nat} (listed : x ∈ (compactAttack f).1)
    (near : adjacent (compactAttack f) x (paletteVertex 2) = true) : x ∈ outer (compactInput f) :=
  mem_outer.mpr ⟨listed,Bool.or_eq_true_iff.mpr (.inr ((adjacent_symm ..).trans near))⟩

private theorem anchor_forms {f : CNF Nat} {a b : Nat}
    (tri : Triangle (compactAttack f,(a,b,paletteVertex 2))) :
    PairIs a b (paletteVertex 0) (paletteVertex 1) ∨
      (∃ v ∈ f.vars,PairIs a b (literalVertex f (v,true)) (literalVertex f (v,false))) ∨
      ∃ c i d,(c,i) ∈ f.zipIdx ∧ d < 2 ∧ PairIs a b (paletteVertex d) (terminal c i d) := by
  have aOuter := base_neighbour_outer (tri.listed List.mem_cons_self) tri.firstBase
  have bOuter := base_neighbour_outer (tri.listed (List.mem_cons_of_mem _ List.mem_cons_self)) tri.secondBase
  obtain ⟨offA,offB⟩ : a ≠ paletteVertex 2 ∧ b ≠ paletteVertex 2 := by
    have distinct : [a,b,paletteVertex 2].Nodup := tri.distinct
    simp at distinct
    exact ⟨distinct.1.2,distinct.2⟩
  have consider {e : Edge} (he : e ∈ SAT.coloringEdges f) (orient : PairIs a b e.1 e.2) :
      PairIs a b (paletteVertex 0) (paletteVertex 1) ∨
        (∃ v ∈ f.vars,PairIs a b (literalVertex f (v,true)) (literalVertex f (v,false))) ∨
        ∃ c i d,(c,i) ∈ f.zipIdx ∧ d < 2 ∧ PairIs a b (paletteVertex d) (terminal c i d) := by
    have neither {x : Nat} (hi : x ∈ inner (compactInput f)) (used : x = e.1 ∨ x = e.2) : False := by
      rcases orient with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases used with eq | eq
      · exact inner_not_outer hi ((l.trans eq.symm) ▸ aOuter)
      · exact inner_not_outer hi ((r.trans eq.symm) ▸ bOuter)
      · exact inner_not_outer hi ((r.trans eq.symm) ▸ bOuter)
      · exact inner_not_outer hi ((l.trans eq.symm) ▸ aOuter)
    rcases raw_cases he with (rfl | rfl | rfl) | ⟨v,hv,varEdge⟩ | ⟨c,i,hc,clauseEdge⟩
    · exact .inl orient
    · simp [PairIs,offA,offB] at orient
    · simp [PairIs,offA,offB] at orient
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
      rcases varEdge with rfl | rfl | rfl
      · exact .inr (.inl ⟨v,hv,orient⟩)
      · simp [PairIs,offA,offB] at orient
      · simp [PairIs,offA,offB] at orient
    · rcases clause_cases clauseEdge with (rfl | rfl | rfl | rfl) | ⟨l,j,hl,stage⟩
      · exact .inr (.inr ⟨c,i,0,hc,by decide,pair_symm orient⟩)
      · simp [PairIs,offA,offB] at orient
      · exact .inr (.inr ⟨c,i,1,hc,by decide,pair_symm orient⟩)
      · simp [PairIs,offA,offB] at orient
      · have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hl)).1
        have left := live_stage_inner hc hj (r := 0) (by decide) (.inl (by decide))
        have right := live_stage_inner hc hj (r := 1) (by decide) (.inl (by decide))
        simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
        rcases stage with rfl | rfl | rfl | rfl | rfl
        · exact (neither left (.inl rfl)).elim
        · exact (neither right (.inl rfl)).elim
        · exact (neither left (.inr rfl)).elim
        · exact (neither left (.inl rfl)).elim
        · exact (neither right (.inl rfl)).elim
  exact (compact_adjacency.mp tri.firstSecond).elim (fun e => consider e (.inl ⟨rfl,rfl⟩))
    (fun e => consider e (.inr ⟨rfl,rfl⟩))

private theorem outer_literal_neighbour {f : CNF Nat} {l : Literal Nat} {x : Nat} (hl : l.1 ∈ f.vars)
    (outside : x ∈ outer (compactInput f)) (near : adjacent (compactAttack f) (literalVertex f l) x = true) :
    x = paletteVertex 2 ∨ x = literalVertex f (l.1,!l.2) := by
  have offGadget (i j r : Nat) := literal_ne_gadget f l i j r
  have offPalette (b : Nat) := literal_ne_palette f l b
  have consider {e : Edge} (he : e ∈ SAT.coloringEdges f) (orient : PairIs (literalVertex f l) x e.1 e.2) :
      x = paletteVertex 2 ∨ x = literalVertex f (l.1,!l.2) := by
    rcases raw_cases he with (rfl | rfl | rfl) | ⟨v,_,varEdge⟩ | ⟨c,i,hc,clauseEdge⟩
    · simp [PairIs,offPalette] at orient
    · simp [PairIs,offPalette] at orient
    · simp [PairIs,offPalette] at orient
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
      rcases varEdge with rfl | rfl | rfl
      · rcases orient with ⟨same,rfl⟩ | ⟨same,rfl⟩
        · rw [literal_inj hl same]
          exact .inr rfl
        · rw [literal_inj hl same]
          exact .inr rfl
      · exact .inl (orient.elim And.right (fun h => (offPalette 2 h.1).elim))
      · exact .inl (orient.elim And.right (fun h => (offPalette 2 h.1).elim))
    · rcases clause_cases clauseEdge with (rfl | rfl | rfl | rfl) | ⟨u,j,hu,stage⟩
      · simp [PairIs,offGadget,offPalette] at orient
      · simp [PairIs,offGadget,offPalette] at orient
      · simp [PairIs,offGadget,offPalette] at orient
      · simp [PairIs,offGadget,offPalette] at orient
      · simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
        rcases stage with rfl | rfl | rfl | rfl | rfl
        · simp [PairIs,offGadget] at orient
        · simp [PairIs,offGadget] at orient
        · simp [PairIs,offGadget] at orient
        · simp [PairIs,offGadget] at orient
        · rcases orient with ⟨same,_⟩ | ⟨_,rfl⟩
          · exact (offGadget _ _ _ same).elim
          · have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hu)).1
            exact (inner_not_outer (live_stage_inner hc hj (r := 1) (by decide) (.inl (by decide))) outside).elim
  exact (compact_adjacency.mp near).elim (fun e => consider e (.inl ⟨rfl,rfl⟩))
    (fun e => consider e (.inr ⟨rfl,rfl⟩))

private theorem terminal_boundary {f : CNF Nat} {c : Clause Nat} {i b : Nat} (hc : (c,i) ∈ f.zipIdx)
    (nonempty : 0 < c.length) (hb : b < 2) :
    terminal c i b ∈ boundary (compactAttack f) (clausePiece f i) := by
  have insert {j : Nat} (hj : j < c.length) {e : Edge} (onStage : e ∈ SAT.stageEdges f i j c[j]) :
      e ∈ SAT.coloringEdges f :=
    stage_insert hc (List.mem_zipIdx_iff_getElem?.mpr (by simp [hj])) onStage
  have add {x y : Nat} (edge : (x,y) ∈ SAT.coloringEdges f) (touch : x ∈ clausePiece f i)
      (fenced : adjacent (compactAttack f) y (paletteVertex 2) = true) :
      y ∈ boundary (compactAttack f) (clausePiece f i) :=
    mem_boundary.mpr ⟨(compact_endpoints edge).2,fun inside =>
      inner_not_outer (piece_member.mp inside).1 (base_neighbour_outer (compact_endpoints edge).2 fenced),
      x,touch,compact_adjacency.mpr (.inr edge)⟩
  interval_cases b
  · have start : (gadgetVertex i 1 0,gadgetVertex i 0 2) ∈ SAT.coloringEdges f :=
      insert (j := 0) nonempty (by simp [SAT.stageEdges])
    exact add start (left_stage_in_piece hc 0 nonempty) (terminal_adjacent hc).2.1
  · let j := c.length-1
    have hj : j < c.length := by dsimp [j]; omega
    have last : j+1 = c.length := by dsimp [j]; omega
    have join : (gadgetVertex i (j+1) 0,gadgetVertex i (j+1) 1) ∈ SAT.coloringEdges f :=
      insert hj (by simp [SAT.stageEdges])
    have touch := piece_follow (left_stage_in_piece hc j hj) (live_stage_inner hc hj (r := 1) (by decide) (.inl (by decide)))
      (compact_adjacency.mpr (.inl join))
    have edge : (gadgetVertex i (j+1) 1,gadgetVertex i (j+1) 2) ∈ SAT.coloringEdges f :=
      insert hj (by simp [SAT.stageEdges])
    have near : adjacent (compactAttack f) (gadgetVertex i (j+1) 2) (paletteVertex 2) = true := by
      rw [last]
      exact (terminal_adjacent hc).2.2.2
    simpa [terminal,last] using add edge touch near

theorem same_base_fence {g : Graph} {t u : PalettePaths.Trio} (a : Triangle (g,t)) (b : Triangle (g,u))
    (same : t.2.2 = u.2.2) : fence (g,t) = fence (g,u) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [exposed_iff a,exposed_iff b]
  change (x = t.2.2 ∨ adjacent g t.2.2 x = true) ↔ (x = u.2.2 ∨ adjacent g u.2.2 x = true)
  rw [same]

private theorem piece_lists_eq {g : Graph} {t u : PalettePaths.Trio} (a : Triangle (g,t)) (b : Triangle (g,u))
    (same : t.2.2 = u.2.2) : pieces (g,t) = pieces (g,u) := by
  have fenceEq := same_base_fence a b same
  have hiddenEq : hidden (g,t) = hidden (g,u) := by simp only [hidden,inner,fenceEq]
  have pieceEq : piece (g,t) = piece (g,u) := funext fun x => by simp only [piece,hiddenEq]
  simp only [pieces,inner,fenceEq,pieceEq]

private theorem free_pin {p : Input} {x : Nat} (baseOff : x ≠ base p)
    (avoid : ∀ y, (y = p.2.1 ∨ y = p.2.2.1) → x ≠ y ∧ adjacent p.1 x y = false) :
    pinned p x = none := by
  obtain ⟨left,offLeft⟩ := avoid p.2.1 (.inl rfl)
  obtain ⟨right,offRight⟩ := avoid p.2.2.1 (.inr rfl)
  simp [pinned,left,right,baseOff,offLeft,offRight]

private theorem guard_port_count {f : CNF Nat} {t : PalettePaths.Trio} {c : Clause Nat} {i d : Nat}
    (tri : Triangle (compactAttack f,t)) (atBase : t.2.2 = paletteVertex 2)
    (hc : (c,i) ∈ f.zipIdx) (wide : c.length = 3) (unique : c.Nodup) (hd : d < 2)
    (atTerminal : pinned (compactAttack f,t) (terminal c i d) = none)
    (atLiteral : ∀ l ∈ c,pinned (compactAttack f,t) (literalVertex f l) = none) :
    ∃ r ∈ pieces (compactAttack f,t),3 < (free (compactAttack f,t) (boundary (compactAttack f) r)).length := by
  let p : Input := (compactAttack f,t)
  let r := clausePiece f i
  have positive : 0 < c.length := by omega
  have present : r ∈ pieces p := by
    have same := piece_lists_eq tri (compact_triangle f) atBase
    rw [same]
    exact clause_piece_live hc positive
  let lits := c.map (literalVertex f)
  have distinct : lits.Nodup := unique.map_on (fun l hl _ _ eq =>
      literal_inj (CNF.mem_vars.mpr ⟨c,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc),l.2,hl⟩) eq)
  have extra : terminal c i d ∉ lits := by
    intro seen
    obtain ⟨l,_,eq⟩ := List.mem_map.mp seen
    exact (literal_ne_gadget f l i _ 2) eq
  have included : terminal c i d :: lits ⊆ free p (boundary p.1 r) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact mem_free.mpr ⟨terminal_boundary hc positive hd,atTerminal⟩
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      have lit := (clause_piece_free hc positive _).mpr (List.mem_map_of_mem hl)
      exact mem_free.mpr ⟨(mem_free.mp lit).1,atLiteral l hl⟩
  have count := (List.nodup_cons.mpr ⟨extra,distinct⟩).length_le_of_subset included
  refine ⟨r,present,?_⟩
  change 3 < (free p (boundary p.1 r)).length
  simp only [List.length_cons,lits,List.length_map,wide] at count
  omega

def SeparatedRows (f : CNF Nat) : Prop :=
  ∃ c i d j,(c,i) ∈ f.zipIdx ∧ (d,j) ∈ f.zipIdx ∧ c.length = 3 ∧ d.length = 3 ∧
    c.Nodup ∧ d.Nodup ∧ i ≠ j ∧ ∀ l ∈ c,∀ r ∈ d,l.1 ≠ r.1

private theorem row_avoiding_name {f : CNF Nat} (guards : SeparatedRows f) (v : Nat) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ c.length = 3 ∧ c.Nodup ∧ ∀ l ∈ c,l.1 ≠ v := by
  obtain ⟨c,i,d,j,hc,hd,wc,wd,uc,ud,_,apart⟩ := guards
  by_cases common : ∃ l ∈ c,l.1 = v
  · obtain ⟨l,hl,eq⟩ := common
    exact ⟨d,j,hd,wd,ud,fun r hr hit => apart l hl r hr (eq.trans hit.symm)⟩
  · exact ⟨c,i,hc,wc,uc,fun l hl hit => common ⟨l,hl,hit⟩⟩

private theorem row_avoiding_index {f : CNF Nat} (guards : SeparatedRows f) (k : Nat) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ c.length = 3 ∧ c.Nodup ∧ i ≠ k := by
  obtain ⟨c,i,d,j,hc,hd,wc,wd,uc,ud,ij,_⟩ := guards
  by_cases same : i = k
  · exact ⟨d,j,hd,wd,ud,fun h => ij (same.trans h.symm)⟩
  · exact ⟨c,i,hc,wc,uc,same⟩

private theorem rail_pair_breaks_cap {f : CNF Nat} {a b v : Nat}
    (tri : Triangle (compactAttack f,(a,b,paletteVertex 2))) (guards : SeparatedRows f)
    (hv : v ∈ f.vars) (pair : PairIs a b (literalVertex f (v,true)) (literalVertex f (v,false))) :
    ∃ r ∈ pieces (compactAttack f,(a,b,paletteVertex 2)),
      3 < (free (compactAttack f,(a,b,paletteVertex 2)) (boundary (compactAttack f) r)).length := by
  obtain ⟨c,i,hc,wide,unique,offName⟩ := row_avoiding_name guards v
  let p : Input := (compactAttack f,(a,b,paletteVertex 2))
  have anchorLiteral {y : Nat} (hy : y = a ∨ y = b) : ∃ x : Bool,y = literalVertex f (v,x) := by
    rcases hy with rfl | rfl <;> rcases pair with ⟨h,j⟩ | ⟨h,j⟩
    exacts [⟨true,h⟩,⟨false,h⟩,⟨false,j⟩,⟨true,j⟩]
  have positive : 0 < c.length := by omega
  have terminalOuter : terminal c i 0 ∈ outer (compactInput f) :=
    boundary_is_outer (clause_piece_live hc positive) (terminal_boundary hc positive (b := 0) (by decide))
  have openTerm : pinned p (terminal c i 0) = none := by
    apply free_pin (gadget_ne_palette i 0 2 2)
    intro y hy
    change y = a ∨ y = b at hy
    obtain ⟨x,rfl⟩ := anchorLiteral hy
    have off (l : Literal Nat) : terminal c i 0 ≠ literalVertex f l := (literal_ne_gadget f l i 0 2).symm
    refine ⟨off _,Bool.eq_false_iff.mpr ?_⟩
    intro near
    have linked := outer_literal_neighbour (l := (v,x)) hv terminalOuter ((adjacent_symm ..).trans near)
    exact linked.elim (gadget_ne_palette i 0 2 2) (off _)
  have openLits (l : Literal Nat) (hl : l ∈ c) : pinned p (literalVertex f l) = none := by
    have active : l.1 ∈ f.vars := CNF.mem_vars.mpr
      ⟨c,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc),l.2,hl⟩
    apply free_pin (literal_ne_palette f l 2)
    intro y hy
    change y = a ∨ y = b at hy
    obtain ⟨x,rfl⟩ := anchorLiteral hy
    refine ⟨fun eq => offName l hl (congrArg Prod.fst (literal_inj active eq)),Bool.eq_false_iff.mpr ?_⟩
    intro near
    have linked := outer_literal_neighbour active (literal_outer (l := (v,x)) hv) near
    rcases linked with impossible | same
    · exact literal_ne_palette f (v,x) 2 impossible
    · exact offName l hl (congrArg Prod.fst (literal_inj hv same)).symm
  exact guard_port_count tri rfl hc wide unique (d := 0) (by decide) openTerm openLits

private theorem terminal_pair_breaks_cap {f : CNF Nat} {a b : Nat} {d : Clause Nat} {k e : Nat}
    (tri : Triangle (compactAttack f,(a,b,paletteVertex 2))) (guards : SeparatedRows f)
    (he : e < 2) (pair : PairIs a b (paletteVertex e) (terminal d k e)) :
    ∃ r ∈ pieces (compactAttack f,(a,b,paletteVertex 2)),
      3 < (free (compactAttack f,(a,b,paletteVertex 2)) (boundary (compactAttack f) r)).length := by
  obtain ⟨c,i,hc,wide,unique,offIndex⟩ := row_avoiding_index guards k
  let p : Input := (compactAttack f,(a,b,paletteVertex 2))
  let flip := 1-e
  have flipSmall : flip < 2 := by unfold flip; omega
  have anchorType {y : Nat} (hy : y = a ∨ y = b) : y = paletteVertex e ∨ y = terminal d k e := by
    rcases hy with rfl | rfl <;> rcases pair with ⟨h,j⟩ | ⟨h,j⟩
    exacts [.inl h,.inr h,.inr j,.inl j]
  have termOff (q : Clause Nat) (j s m : Nat) : terminal q j s ≠ paletteVertex m :=
    gadget_ne_palette j _ 2 m
  have termLit (q : Clause Nat) (j s : Nat) (l : Literal Nat) : literalVertex f l ≠ terminal q j s :=
    literal_ne_gadget f l j _ 2
  have openTerm : pinned p (terminal c i flip) = none := by
    apply free_pin (termOff c i flip 2)
    intro y hy
    change y = a ∨ y = b at hy
    rcases anchorType hy with h | h
    · subst y
      refine ⟨termOff _ _ _ _,Bool.eq_false_iff.mpr ?_⟩
      intro near
      obtain ⟨row,j,atIdx,eq⟩ := wire_colour_neighbour he (termOff c i flip) near
      have sameIndex : i = j := by simpa [terminal] using congrArg clauseOwner eq
      subst j
      have old : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
      have other : f[i]? = some row := List.mem_zipIdx_iff_getElem?.mp atIdx
      have sameRow := Option.some.inj (old.symm.trans other)
      subst row
      have steps : (if flip = 0 then 0 else c.length) = (if e = 0 then 0 else c.length) := by
        simpa [terminal,gadgetVertex,Nat.pair_eq_pair] using eq
      dsimp [flip] at steps
      have casesE : e = 0 ∨ e = 1 := by omega
      rcases casesE with h | h <;> simp [h,wide] at steps
    · subst y
      have owns : terminal c i flip ≠ terminal d k e := by
        intro eq
        exact offIndex (by simpa [terminal] using congrArg clauseOwner eq)
      refine ⟨owns,Bool.eq_false_iff.mpr ?_⟩
      intro near
      have same := wire_neighbour_owner (termOff d k e) ((adjacent_symm ..).trans near)
      exact offIndex (by simpa [terminal] using same.symm)
  have openLits (l : Literal Nat) (hl : l ∈ c) : pinned p (literalVertex f l) = none := by
    have active : l.1 ∈ f.vars := CNF.mem_vars.mpr
      ⟨c,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc),l.2,hl⟩
    apply free_pin (literal_ne_palette f l 2)
    intro y hy
    change y = a ∨ y = b at hy
    rcases anchorType hy with h | h
    · subst y
      refine ⟨literal_ne_palette f l e,Bool.eq_false_iff.mpr ?_⟩
      intro near
      obtain ⟨row,j,_,eq⟩ := wire_colour_neighbour he (literal_ne_palette f l) near
      exact termLit row j e l eq
    · subst y
      refine ⟨termLit _ _ _ _,Bool.eq_false_iff.mpr ?_⟩
      intro near
      obtain ⟨ux,uy⟩ := (compact_adjacency.mp near).elim
        (fun hit => compact_endpoints hit) (fun hit => (compact_endpoints hit).symm)
      have outerGate : terminal d k e ∈ outer (compactInput f) := by
        have inSlots : terminal d k e = a ∨ terminal d k e = b := by
          rcases pair with ⟨_,rfl⟩ | ⟨rfl,_⟩
          · exact .inr rfl
          · exact .inl rfl
        exact base_neighbour_outer uy (inSlots.elim (fun eq => eq.symm ▸ tri.firstBase)
          (fun eq => eq.symm ▸ tri.secondBase))
      exact (outer_literal_neighbour active outerGate near).elim (termOff _ _ _ _)
        (fun eq => termLit _ _ _ _ eq.symm)
  exact guard_port_count tri rfl hc wide unique flipSmall openTerm openLits

theorem compact_anchors_rigid {f : CNF Nat} {a b : Nat} (tri : Triangle (compactAttack f,(a,b,paletteVertex 2)))
    (guards : SeparatedRows f) (fits : ∀ r ∈ pieces (compactAttack f,(a,b,paletteVertex 2)),
      (free (compactAttack f,(a,b,paletteVertex 2)) (boundary (compactAttack f) r)).length ≤ 3) :
    PairIs a b (paletteVertex 0) (paletteVertex 1) := by
  rcases anchor_forms tri with result | ⟨v,hv,pair⟩ | ⟨d,k,e,_,he,pair⟩
  · exact result
  · obtain ⟨r,hr,large⟩ := rail_pair_breaks_cap tri guards hv pair
    exact (Nat.not_lt_of_ge (fits r hr) large).elim
  · obtain ⟨r,hr,large⟩ := terminal_pair_breaks_cap tri guards he pair
    exact (Nat.not_lt_of_ge (fits r hr) large).elim

def swapped (p : Input) : Input := (p.1,(p.2.2.1,p.2.1,base p))

theorem swapped_triangle {p : Input} (tri : Triangle p) : Triangle (swapped p) := by
  refine ⟨?_,?_,(adjacent_symm ..).trans tri.firstSecond,tri.secondBase,tri.firstBase⟩
  · intro x hx
    apply tri.listed
    simpa [slots,swapped,base,or_comm,or_left_comm] using hx
  · simpa [slots,swapped,base,List.nodup_cons,ne_comm,and_assoc,and_left_comm,and_comm] using tri.distinct

private def swapColour (c : Colour) : Colour := if c = 0 then 1 else if c = 1 then 0 else 2

private theorem swap_colour_twice (c : Colour) : swapColour (swapColour c) = c := by
  have all : ∀ k : Colour,swapColour (swapColour k) = k := by decide +kernel
  exact all c

private theorem swap_colour_injective : Function.Injective swapColour :=
  fun x y h => (swap_colour_twice x).symm.trans ((congrArg swapColour h).trans (swap_colour_twice y))

private def flipBits (a : Nat → Bool) (x : Nat) : Bool := !a x

private theorem read_swapped {f : CNF Nat} (nonempty : ∀ c ∈ f,0 < c.length) (a : Nat → Bool) (x : Nat) :
    readPaint (swapped (compactInput f)) a x = swapColour (readPaint (compactInput f) (flipBits a) x) := by
  by_cases first : x = paletteVertex 0
  · subst x
    simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,paletteVertex,Nat.pair_eq_pair]
  by_cases second : x = paletteVertex 1
  · subst x
    simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,paletteVertex,Nat.pair_eq_pair]
  by_cases third : x = paletteVertex 2
  · subst x
    simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,paletteVertex,Nat.pair_eq_pair]
  cases edge0 : adjacent (compactAttack f) x (paletteVertex 0) <;>
    cases edge1 : adjacent (compactAttack f) x (paletteVertex 1)
  · cases flag : a x <;>
      simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,flipBits,
        first,second,third,edge0,edge1,flag]
  · simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,first,second,third,edge0,edge1]
  · simp [swapped,compactInput,base,readPaint,colourNumber,pinned,tint,swapColour,first,second,third,edge0,edge1]
  · have live : x ∈ (compactAttack f).1 := (compact_adjacency.mp edge0).elim
      (fun he => (compact_endpoints he).1) (fun he => (compact_endpoints he).2)
    have off (b : Nat) : x ≠ paletteVertex b := by
      intro eq
      have bound := BaseRigidity.palette_live_small (eq ▸ live)
      interval_cases b <;> contradiction
    obtain ⟨b,hb,none⟩ := BaseRigidity.no_both_anchors nonempty off
    interval_cases b <;> simp_all

theorem swapped_rows_eval {f : CNF Nat} (nonempty : ∀ c ∈ f,0 < c.length)
    (width : ∀ c ∈ f,c.length ≤ 3)
    (fits : ∀ r ∈ pieces (swapped (compactInput f)),capacity 8 3 (swapped (compactInput f)) r = true)
    (a : Nat → Bool) :
    (compiled 8 3 (swapped (compactInput f))).eval a =
      (compiled 8 3 (compactInput f)).eval (flipBits a) := by
  let p := compactInput f
  let q := swapped p
  have tri : Triangle p := compact_triangle f
  have reverse : Triangle q := swapped_triangle tri
  have originalFits : ∀ r ∈ pieces p,capacity 8 3 p r = true := fun _ hr => compact_capacity width hr
  have exterior : outer q = outer p := by
    have eq : fence q = fence p := same_base_fence reverse tri rfl
    change q.1.1.dedup.filter (fence q) = p.1.1.dedup.filter (fence p)
    rw [eq]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [RailSemantics.compiled_extension reverse fits,RailSemantics.compiled_extension tri originalFits]
  have proper {c : Nat → Colour} (good : Proper p.1 c) : Proper p.1 (swapColour ∘ c) :=
    fun x hx y hy e same => good x hx y hy e (swap_colour_injective same)
  constructor
  · rintro ⟨c,good,agree⟩
    refine ⟨swapColour ∘ c,proper good,?_⟩
    intro x hx
    have xq : x ∈ outer q := exterior.symm ▸ hx
    rw [Function.comp_apply,agree x xq,read_swapped nonempty a x,swap_colour_twice]
  · rintro ⟨c,good,agree⟩
    refine ⟨swapColour ∘ c,proper good,?_⟩
    intro x hx
    have xp : x ∈ outer p := exterior ▸ hx
    rw [Function.comp_apply,agree x xp,read_swapped nonempty a x]

private def guardA : Clause Nat := [(0,true),(0,false),(1,true)]
private def guardB : Clause Nat := [(2,true),(2,false),(3,true)]

def pad (f : CNF Nat) : CNF Nat := BaseRigidity.pad f ++ [guardA,guardB]

theorem pad_vars {f : CNF Nat} {x : Nat} (seen : x ∈ (pad f).vars) :
    x ∈ f.vars ∨ x ∈ ([0,1,2,3] : List Nat) := by
  rw [pad,CNF.vars_append] at seen
  rcases List.mem_append.mp seen with source | guards
  · rcases BaseRigidity.pad_vars source with original | rfl
    · exact .inl original
    · exact .inr List.mem_cons_self
  · have guardVars : CNF.vars [guardA,guardB] = [0,0,1,2,2,3] := by decide
    exact .inr (by simpa [guardVars,or_assoc] using guards)

theorem pad_guard_names (f : CNF Nat) : ([0,1,2,3] : List Nat) ⊆ (pad f).vars := by
  have guards : ([0,1,2,3] : List Nat) ⊆ CNF.vars [guardA,guardB] := by decide
  rw [pad,CNF.vars_append]
  exact fun x hx => List.mem_append_right _ (guards hx)

theorem pad_guard_live (f : CNF Nat) : 0 ∈ (pad f).vars :=
  pad_guard_names f List.mem_cons_self

theorem pad_eval (f : CNF Nat) (σ : Nat → Bool) : (pad f).eval σ = f.eval σ := by
  have yes : CNF.eval σ [guardA,guardB] = true := by
    cases a : σ 0 <;> cases b : σ 2 <;>
      simp [guardA,guardB,CNF.eval_cons,Clause.eval_cons,Literal.eval,a,b]
  rw [pad,CNF.eval_append,BaseRigidity.pad_eval,yes,Bool.and_true]

theorem pad_guards (f : CNF Nat) : SeparatedRows (pad f) := by
  let g := pad f
  have a : guardA ∈ g := List.mem_append_right _ (by simp)
  have b : guardB ∈ g := List.mem_append_right _ (by simp)
  obtain ⟨i,hi,aEq⟩ := List.getElem_of_mem a
  obtain ⟨j,hj,bEq⟩ := List.getElem_of_mem b
  have atA : (guardA,i) ∈ g.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi,aEq])
  have atB : (guardB,j) ∈ g.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj,bEq])
  refine ⟨guardA,i,guardB,j,atA,atB,rfl,rfl,by decide,by decide,?_,?_⟩
  · intro same
    subst j
    exact (by decide : guardA ≠ guardB) (aEq.symm.trans bEq)
  · intro l hl r hr
    simp only [guardA,guardB,List.mem_cons,List.not_mem_nil,or_false] at hl hr
    rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> decide

theorem pad_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : ∀ c ∈ pad f,c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with old | added
  · exact BaseRigidity.pad_width width c old
  · rcases List.mem_pair.mp added with rfl | rfl <;> decide

theorem pad_nonempty (f : CNF Nat) : ∀ c ∈ pad f,0 < c.length := by
  intro c hc
  rcases List.mem_append.mp hc with old | added
  · exact (BaseRigidity.pad_shape f).2.1 c old
  · rcases List.mem_pair.mp added with rfl | rfl <;> decide

theorem pad_poly : ComputableInPolyTime pad encCNF encCNF :=
  listAppend' BaseRigidity.pad_poly (const [guardA,guardB])

theorem padded_observation_total {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∃ s,observedSummary (pad f) = some s := observed_summary_total (pad_width width)

theorem padded_observation_poly :
    ComputableInPolyTime (observedSummary ∘ pad) encCNF (encOption encCNF) :=
  observed_summary_poly.comp pad_poly

def phaseBits (flipped : Bool) (a : Nat → Bool) : Nat → Bool :=
  if flipped then flipBits a else a

private theorem phase_comp (flipped : Bool) (a : Nat → Bool) (code : Nat → Nat) :
    phaseBits flipped (a ∘ code) = phaseBits flipped a ∘ code := by cases flipped <;> rfl

theorem phase_twice (flipped : Bool) (a : Nat → Bool) :
    phaseBits flipped (phaseBits flipped a) = a := by
  cases flipped
  · rfl
  · funext x
    simp [phaseBits,flipBits]

private theorem phase_majority (flipped : Bool) (a b c : Nat → Bool) :
    phaseBits flipped (fun x => majority (a x) (b x) (c x)) =
      (fun x => majority (phaseBits flipped a x) (phaseBits flipped b x) (phaseBits flipped c x)) := by
  cases flipped
  · rfl
  · exact funext fun x => RailSemantics.majority_not (a x) (b x) (c x)

private theorem majority_conjugate (g h : CNF Nat) (flip : Bool)
    (same : ∀ a,g.eval a = h.eval (phaseBits flip a)) :
    MajorityClosed (fun a => g.eval a = true) ↔ MajorityClosed (fun a => h.eval a = true) := by
  constructor
  · intro closed a b c ha hb hc
    have lift (σ : Nat → Bool) (yes : h.eval σ = true) : g.eval (phaseBits flip σ) = true := by
      rwa [same,phase_twice]
    have model := closed _ _ _ (lift a ha) (lift b hb) (lift c hc)
    change g.eval (fun x => majority (phaseBits flip a x) (phaseBits flip b x) (phaseBits flip c x)) = true at model
    rw [same,phase_majority,phase_twice,phase_twice,phase_twice] at model
    exact model
  · intro closed a b c ha hb hc
    rw [same] at ha hb hc
    rw [same,phase_majority]
    exact closed _ _ _ ha hb hc

theorem compile_output {p : Input} {s : CNF Nat} {m k : Nat} (hit : compile m k p = some s) :
    s = compiled m k p := by
  obtain ⟨tri,caps⟩ := compile_shape hit
  have c1 := triangle_test_exact.mpr tri
  have c2 := List.all_eq_true.mpr caps
  simpa only [compile,c1,c2,Bool.and_self,ite_true,Option.some.injEq,eq_comm] using hit

attribute [local irreducible] compactAttack in
theorem selected_palette_eval {f : CNF Nat} {h : Graph} {code : Nat → Nat} {t : PalettePaths.Trio}
    (img : AdjacencyImage (compactInput f).1 h code) (many : 9 ≤ f.length)
    (nonempty : ∀ c ∈ f,0 < c.length) (width : ∀ c ∈ f,c.length ≤ 3) (guards : SeparatedRows f)
    {s : CNF Nat} (hit : compile 8 3 (h,t) = some s) :
    ∃ flip : Bool,t = (if flip then (code (paletteVertex 1),code (paletteVertex 0),code (paletteVertex 2))
        else (code (paletteVertex 0),code (paletteVertex 1),code (paletteVertex 2))) ∧
      ∀ a,s.eval a = (compiled 8 3 (moved (compactInput f) h code)).eval (phaseBits flip a) := by
  obtain ⟨⟨a,b,z⟩,movedEq,tri,fit⟩ := compile_pullback img hit
  have ternary : ∃ c ∈ f,c.length = 3 := by
    obtain ⟨c,i,_,_,hc,_,wide,_⟩ := guards
    exact ⟨c,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc),wide⟩
  have rightBase : z = paletteVertex 2 := BaseRigidity.compact_base_rigid tri many nonempty ternary
    (fun r hr => of_decide_eq_true (Bool.and_eq_true_iff.mp (fit r hr)).1)
  subst z
  have anchorPair := compact_anchors_rigid tri guards (fun r hr =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp (fit r hr)).2)
  have summary := compile_output hit
  rcases anchorPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨false,?_,fun σ => ?_⟩
    · exact congrArg Prod.snd movedEq.symm
    · rw [summary,← movedEq]
      rfl
  · refine ⟨true,?_,fun σ => ?_⟩
    · exact congrArg Prod.snd movedEq.symm
    · let p := compactInput f
      let q := swapped p
      have fromImg : AdjacencyImage q.1 h code := img
      have qTri : Triangle q := tri
      have qFits : ∀ r ∈ pieces q,capacity 8 3 q r = true := fit
      have oldMoved : moved q h code = (h,t) := movedEq
      have mainTri := compact_triangle f
      have mainFits : ∀ r ∈ pieces p,capacity 8 3 p r = true := fun _ hr => compact_capacity width hr
      calc
        s.eval σ = (compiled 8 3 (moved q h code)).eval σ := by rw [summary,oldMoved]
        _ = (compiled 8 3 q).eval (σ ∘ code) := RailSemantics.compiled_image_eval fromImg qTri qFits σ
        _ = (compiled 8 3 p).eval (flipBits (σ ∘ code)) := swapped_rows_eval nonempty width qFits _
        _ = (compiled 8 3 (moved p h code)).eval (phaseBits true σ) := by
          rw [RailSemantics.compiled_image_eval img mainTri mainFits,← phase_comp]
          rfl

private theorem actual_padded_normal_form {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (pad f) = some s) :
    ∃ h code t flip,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput (pad f)).1 = some h ∧
      AdjacencyImage (compactInput (pad f)).1 h code ∧ compile 8 3 (h,t) = some s ∧
      t = (if flip then (code (paletteVertex 1),code (paletteVertex 0),code (paletteVertex 2))
        else (code (paletteVertex 0),code (paletteVertex 1),code (paletteVertex 2))) ∧
      ∀ a,s.eval a = (compiled 8 3 (moved (compactInput (pad f)) h code)).eval (phaseBits flip a) := by
  obtain ⟨h,code,found,img⟩ := observed_recovered_compact_image (pad f)
  have got : discover 8 3 h = some s := by simpa [observedSummary,graphSummary,found] using hit
  obtain ⟨t,_,chosen⟩ := List.exists_of_findSome?_eq_some got
  have many : 9 ≤ (pad f).length := (BaseRigidity.pad_shape f).1.trans
    (by simp only [pad,List.length_append]; omega)
  have ordinary := pad_width width
  obtain ⟨flip,order,formula⟩ := selected_palette_eval img many (pad_nonempty f) ordinary (pad_guards f) chosen
  exact ⟨h,code,t,flip,found,img,chosen,order,formula⟩

theorem actual_padded_palette_semantics {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (pad f) = some s) :
    ∃ h code t flip,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput (pad f)).1 = some h ∧
      AdjacencyImage (compactInput (pad f)).1 h code ∧ compile 8 3 (h,t) = some s ∧
      t = (if flip then (code (paletteVertex 1),code (paletteVertex 0),code (paletteVertex 2))
        else (code (paletteVertex 0),code (paletteVertex 1),code (paletteVertex 2))) ∧
      ∀ a,s.eval a = true ↔ RailSemantics.railConsistent (pad f) (phaseBits flip a ∘ code) ∧
        f.eval (RailSemantics.sourceAssignment (pad f) (phaseBits flip a ∘ code)) = true := by
  obtain ⟨h,code,t,flip,found,img,chosen,order,formula⟩ := actual_padded_normal_form width hit
  have ordinary := pad_width width
  refine ⟨h,code,t,flip,found,img,chosen,order,?_⟩
  intro a
  rw [formula a,RailSemantics.compiled_image_eval img (compact_triangle _)
    (fun _ hr => compact_capacity ordinary hr),RailSemantics.canonical_rows_eval ordinary,pad_eval]

def ExactBinaryProjection (s : CNF Nat) : Prop :=
  ∃ b : CNF Nat,∃ names : List Nat,(∀ r ∈ b,r.length ≤ 2) ∧
    ∀ a,s.eval a = true ↔ GuardedCoreProjection.Projects b names a

theorem actual_padded_binary_iff {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (pad f) = some s) :
    ExactBinaryProjection s ↔ MajorityClosed (fun a => f.eval a = true) := by
  obtain ⟨h,code,_,flip,_,img,_,_,formula⟩ := actual_padded_normal_form width hit
  rw [ExactBinaryProjection,RailSemantics.binary_projection_iff_majority,majority_conjugate s _ flip formula,
    RailSemantics.transported_majority_invariant (pad_width width) img]
  simp only [pad_eval]

private theorem pair_width (sign : Bool) : ∀ r ∈ SourceGate.paired sign,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_pair.mp hr with rfl | rfl <;> simp

private theorem opposite_pair_majority : MajorityClosed (fun a => (SourceGate.paired false).eval a = true) := by
  have changed (a : Nat → Bool) :
      (SourceGate.paired false).eval a = CNF.eval a [[(0,true),(1,true)]] := by
    rw [← SourceGate.reduced_eval (SourceGate.paired false) a,SourceGate.paired_merges]
  have close := BinaryCoreSummary.widthTwo_majority [[(0,true),(1,true)]] (by simp)
  intro a b c ha hb hc
  rw [changed]
  exact close a b c ((changed a).symm.trans ha) ((changed b).symm.trans hb) ((changed c).symm.trans hc)

private theorem same_pair_majority_failure : ¬ MajorityClosed (fun a => (SourceGate.paired true).eval a = true) := by
  intro closed
  let a (x : Nat) := x == 0
  let b (x : Nat) := x == 1
  let c (x : Nat) := x == 2
  have ha : (SourceGate.paired true).eval a = true := by decide +kernel
  have hb : (SourceGate.paired true).eval b = true := by decide +kernel
  have hc : (SourceGate.paired true).eval c = true := by decide +kernel
  have fails : (SourceGate.paired true).eval (fun x => majority (a x) (b x) (c x)) = false := by decide +kernel
  exact Bool.false_ne_true (fails.symm.trans (closed a b c ha hb hc))

theorem actual_padded_sign_controls :
    ∃ s t,observedSummary (pad (SourceGate.paired false)) = some s ∧
      observedSummary (pad (SourceGate.paired true)) = some t ∧
      ExactBinaryProjection s ∧ ¬ ExactBinaryProjection t := by
  obtain ⟨s,left⟩ := padded_observation_total (pair_width false)
  obtain ⟨t,right⟩ := padded_observation_total (pair_width true)
  exact ⟨s,t,left,right,(actual_padded_binary_iff (pair_width false) left).mpr opposite_pair_majority,
    fun projected => same_pair_majority_failure ((actual_padded_binary_iff (pair_width true) right).mp projected)⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.AnchorRigidity
