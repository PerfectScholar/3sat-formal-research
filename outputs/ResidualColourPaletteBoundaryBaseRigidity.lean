import ResidualColourPaletteBoundaryCompactEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.BaseRigidity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open SAT (paletteVertex literalVertex gadgetVertex)
open CompactGeometry (raw_cases clause_cases clause_insert stage_insert compact_endpoints compact_adjacency
  terminal_adjacent clauseOwner gadget_owner piece_follow)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open PalettePaths (slots AdjacencyImage)
open TerminalPadding.PairBank.Choice

set_option maxRecDepth 6000
set_option maxHeartbeats 950000

def terminal (c : Clause Nat) (i b : Nat) : Nat :=
  gadgetVertex i (if b = 0 then 0 else c.length) 2

private theorem gadget_not_palette (i j r b : Nat) : gadgetVertex i j r ≠ paletteVertex b := by
  simp [gadgetVertex,paletteVertex,Nat.pair_eq_pair]

private theorem literal_not_palette (f : CNF Nat) (l : Literal Nat) (b : Nat) :
    literalVertex f l ≠ paletteVertex b := by simp [literalVertex,paletteVertex,Nat.pair_eq_pair]

private theorem wire_not_literal (f : CNF Nat) (l : Literal Nat) (i j : Nat) :
    gadgetVertex i j 2 ≠ literalVertex f l := by simp [literalVertex,gadgetVertex,Nat.pair_eq_pair]

private theorem palette_inj {a b : Nat} (h : paletteVertex a = paletteVertex b) : a = b := by
  simpa [paletteVertex,Nat.pair_eq_pair] using h

theorem exposed_iff {p : Input} (tri : Triangle p) (x : Nat) :
    fence p x = true ↔ x = base p ∨ adjacent p.1 (base p) x = true := by
  rw [fence,Bool.or_eq_true,List.contains_iff_mem]
  refine ⟨?_,fun h => h.elim (fun eq => .inl (eq.symm ▸ by simp [slots,base])) .inr⟩
  rintro (among | edge)
  · change x ∈ [p.2.1,p.2.2.1,base p] at among
    simp only [List.mem_cons,List.not_mem_nil,or_false] at among
    rcases among with rfl | rfl | rfl
    · exact .inr ((adjacent_symm ..).trans tri.firstBase)
    · exact .inr ((adjacent_symm ..).trans tri.secondBase)
    · exact .inl rfl
  · exact .inr edge

private theorem represented_vertices {f : CNF Nat} {x y : Nat}
    (edge : adjacent (compactAttack f) x y = true) : x ∈ (compactAttack f).1 ∧ y ∈ (compactAttack f).1 :=
  (compact_adjacency.mp edge).elim (fun h => compact_endpoints h) (fun h => (compact_endpoints h).symm)

theorem wire_colour_neighbour {f : CNF Nat} {b x : Nat} (hb : b < 2)
    (outside : ∀ d,x ≠ paletteVertex d) (edge : adjacent (compactAttack f) x (paletteVertex b) = true) :
    ∃ c i,(c,i) ∈ f.zipIdx ∧ x = terminal c i b := by
  have different (i j r : Nat) : paletteVertex b ≠ gadgetVertex i j r := (gadget_not_palette i j r b).symm
  have noLit (l : Literal Nat) : paletteVertex b ≠ literalVertex f l := (literal_not_palette f l b).symm
  have noBase : paletteVertex b ≠ paletteVertex 2 := fun eq => (Nat.ne_of_lt hb) (palette_inj eq)
  have consider {e : Edge} (he : e ∈ SAT.coloringEdges f)
      (ends : (x = e.1 ∧ paletteVertex b = e.2) ∨ (x = e.2 ∧ paletteVertex b = e.1)) :
      ∃ c i,(c,i) ∈ f.zipIdx ∧ x = terminal c i b := by
    rcases raw_cases he with palette | ⟨v,_,varEdge⟩ | ⟨c,i,hc,localEdge⟩
    · rcases palette with rfl | rfl | rfl <;> simp [outside] at ends
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
      rcases varEdge with rfl | rfl | rfl <;> simp [outside,noLit,noBase] at ends
    · rcases clause_cases localEdge with (rfl | rfl | rfl | rfl) | ⟨l,j,_,stage⟩
      · simp only [different,and_false,or_false] at ends
        obtain ⟨left,right⟩ := ends
        have eq := palette_inj right
        exact ⟨c,i,hc,by simpa [terminal,eq] using left⟩
      · simp [different,noBase] at ends
      · simp only [different,and_false,or_false] at ends
        obtain ⟨left,right⟩ := ends
        have eq := palette_inj right
        exact ⟨c,i,hc,by simpa [terminal,eq] using left⟩
      · simp [different,noBase] at ends
      · simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
        rcases stage with rfl | rfl | rfl | rfl | rfl <;> simp [different,noLit] at ends
  exact (compact_adjacency.mp edge).elim (fun h => consider h (.inl ⟨rfl,rfl⟩))
    (fun h => consider h (.inr ⟨rfl,rfl⟩))

theorem wire_neighbour_owner {f : CNF Nat} {x i j : Nat} (outside : ∀ d,x ≠ paletteVertex d)
    (edge : adjacent (compactAttack f) x (gadgetVertex i j 2) = true) : clauseOwner x = i := by
  let g := gadgetVertex i j 2
  have offPalette (d : Nat) : g ≠ paletteVertex d := gadget_not_palette i j 2 d
  have offLiteral (l : Literal Nat) : g ≠ literalVertex f l := wire_not_literal f l i j
  have roleOff (u v r : Nat) (hr : r ≠ 2) : g ≠ gadgetVertex u v r := by
    intro eq
    have digits : i = u ∧ j = v ∧ 2 = r := by simpa [g,gadgetVertex,Nat.pair_eq_pair] using eq
    exact hr digits.2.2.symm
  have consider {e : Edge} (he : e ∈ SAT.coloringEdges f)
      (ends : (x = e.1 ∧ g = e.2) ∨ (x = e.2 ∧ g = e.1)) : clauseOwner x = i := by
    rcases raw_cases he with palette | ⟨v,_,varEdge⟩ | ⟨c,k,_,localEdge⟩
    · rcases palette with rfl | rfl | rfl <;> simp [outside] at ends
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at varEdge
      rcases varEdge with rfl | rfl | rfl <;> simp [offPalette,offLiteral] at ends
    · rcases clause_cases localEdge with (rfl | rfl | rfl | rfl) | ⟨l,k',_,stage⟩
      · simp [outside,offPalette] at ends
      · simp [outside,offPalette] at ends
      · simp [outside,offPalette] at ends
      · simp [outside,offPalette] at ends
      · have off0 (u v : Nat) := roleOff u v 0 (by decide)
        have off1 (u v : Nat) := roleOff u v 1 (by decide)
        simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
        rcases stage with rfl | rfl | rfl | rfl | rfl <;>
          simp only [off0,off1,offLiteral,and_false,or_false,false_or] at ends
        all_goals
          obtain ⟨rfl,same⟩ := ends
          simpa [g] using (congrArg clauseOwner same).symm
  exact (compact_adjacency.mp edge).elim (fun h => consider h (.inl ⟨rfl,rfl⟩))
    (fun h => consider h (.inr ⟨rfl,rfl⟩))

theorem no_both_anchors {f : CNF Nat} (nonempty : ∀ c ∈ f,0 < c.length) {x : Nat}
    (away : ∀ b,x ≠ paletteVertex b) :
    ∃ b < 2,adjacent (compactAttack f) x (paletteVertex b) = false := by
  cases h0 : adjacent (compactAttack f) x (paletteVertex 0)
  · exact ⟨0,by decide,h0⟩
  cases h1 : adjacent (compactAttack f) x (paletteVertex 1)
  · exact ⟨1,by decide,h1⟩
  obtain ⟨c,i,hc,same0⟩ := wire_colour_neighbour (b := 0) (by decide) away h0
  obtain ⟨d,j,hd,same1⟩ := wire_colour_neighbour (b := 1) (by decide) away h1
  have same : i = j := by simpa [terminal] using congrArg clauseOwner (same0.symm.trans same1)
  subst j
  have lengthD : 0 < d.length := nonempty _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hd))
  have zero : 0 = d.length := by
    simpa [terminal,gadgetVertex,Nat.pair_eq_pair] using same0.symm.trans same1
  omega

private theorem inner_of_no_neighbour {p : Input} (tri : Triangle p) {v : Nat} (live : v ∈ p.1.1)
    (different : v ≠ base p) (off : adjacent p.1 (base p) v = false) : v ∈ inner p :=
  mem_inner.mpr ⟨live,Bool.eq_false_iff.mpr (fun h => (exposed_iff tri v).mp h |>.elim different
    (fun near => Bool.false_ne_true (off.symm.trans near)))⟩

private theorem terminal_touches {f : CNF Nat} {c : Clause Nat} {i b : Nat} (hc : (c,i) ∈ f.zipIdx)
    (hb : b < 2) : adjacent (compactAttack f) (terminal c i b) (paletteVertex b) = true := by
  interval_cases b
  · simpa [terminal] using (terminal_adjacent hc).1
  · simpa [terminal] using (terminal_adjacent hc).2.2.1

theorem nonpalette_base_has_large_piece {f : CNF Nat} {t : PalettePaths.Trio}
    (tri : Triangle (compactAttack f,t)) (many : 9 ≤ f.length)
    (nonempty : ∀ c ∈ f,0 < c.length) (away : ∀ b,t.2.2 ≠ paletteVertex b) :
    ∃ r ∈ pieces (compactAttack f,t),8 < r.length := by
  let p : Input := (compactAttack f,t)
  obtain ⟨b,hb,notNear⟩ := no_both_anchors nonempty away
  let k := clauseOwner (base p)
  let is := (List.range 9).erase k
  let v (i : Nat) := terminal (f[i]?.getD []) i b
  have n : 8 ≤ is.length := by
    unfold is
    rw [List.length_erase]
    simp
    split <;> omega
  have iRange {i : Nat} (hi : i ∈ is) : i < f.length :=
    (List.mem_range.mp (List.erase_subset hi)).trans_le many
  have notOwner {i : Nat} (hi : i ∈ is) : i ≠ k := by
    intro eq
    exact (List.nodup_range.not_mem_erase) (eq ▸ hi)
  have selected {i : Nat} (hi : i ∈ is) : (f[i]?.getD [],i) ∈ f.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem (iRange hi),Option.getD_some]
  have linked {i : Nat} (hi : i ∈ is) : adjacent p.1 (v i) (paletteVertex b) = true :=
    terminal_touches (selected hi) hb
  have owns (i : Nat) : clauseOwner (v i) = i := by simp [v,terminal]
  have allInner {i : Nat} (hi : i ∈ is) : v i ∈ inner p := by
    have off : adjacent p.1 (base p) (v i) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      exact notOwner hi (wire_neighbour_owner (j := if b = 0 then 0 else (f[i]?.getD []).length) away hit).symm
    have distinct : v i ≠ base p := fun eq => notOwner hi ((owns i).symm.trans (congrArg clauseOwner eq))
    exact inner_of_no_neighbour tri (represented_vertices (linked hi)).1 distinct off
  have ctr : paletteVertex b ∈ inner p := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil is (fun h => by simp [h] at n)
    exact inner_of_no_neighbour tri (represented_vertices (linked hi)).2 (away b).symm notNear
  let r := piece p (paletteVertex b)
  refine ⟨r,component_is_piece ctr,?_⟩
  have children : is.map v ⊆ r := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact piece_follow (piece_root ctr) (allInner hi) ((adjacent_symm ..).trans (linked hi))
  have distinctIndices : is.Nodup := (show is.Sublist (List.range 9) from List.erase_sublist).nodup List.nodup_range
  have unique : (is.map v).Nodup := distinctIndices.map_on
    (fun i _ j _ same => (owns i).symm.trans ((congrArg clauseOwner same).trans (owns j)))
  have centerNew : paletteVertex b ∉ is.map v := by
    rintro hv
    obtain ⟨i,_,same⟩ := List.mem_map.mp hv
    exact gadget_not_palette _ _ _ _ same
  have tooMany := (List.nodup_cons.mpr ⟨centerNew,unique⟩).length_le_of_subset (show
      paletteVertex b :: is.map v ⊆ r from by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | included
        · exact piece_root ctr
        · exact children included)
  simp only [List.length_cons,List.length_map] at tooMany
  omega

private theorem stage_path {f : CNF Nat} {c : Clause Nat} {i j : Nat} (hc : (c,i) ∈ f.zipIdx)
    (hj : j < c.length) :
    adjacent (compactAttack f) (gadgetVertex i j 2) (gadgetVertex i (j+1) 0) = true ∧
      adjacent (compactAttack f) (gadgetVertex i (j+1) 0) (gadgetVertex i (j+1) 1) = true ∧
      adjacent (compactAttack f) (gadgetVertex i (j+1) 1) (gadgetVertex i (j+1) 2) = true := by
  have atIndex : (c[j],j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hj])
  exact ⟨compact_adjacency.mpr (.inr (stage_insert hc atIndex (by simp [SAT.stageEdges]))),
    compact_adjacency.mpr (.inl (stage_insert hc atIndex (by simp [SAT.stageEdges]))),
    compact_adjacency.mpr (.inl (stage_insert hc atIndex (by simp [SAT.stageEdges])))⟩

private def spineSites (b : Nat) : List (Nat × Nat) :=
  if b = 0 then [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
  else [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]

private def spine (b i : Nat) : List Nat := (spineSites b).map fun s => gadgetVertex i s.1 s.2

private theorem spine_nodup (b i : Nat) : (spine b i).Nodup := by
  have distinct : (spineSites b).Nodup := by
    by_cases same : b = 0
    · simp only [spineSites,same,ite_true]; decide
    · simp only [spineSites,same,ite_false]; decide
  apply (List.nodup_map_iff_inj_on distinct).mpr
  rintro ⟨u,v⟩ _ ⟨s,t⟩ _ eq
  simpa [gadgetVertex,Nat.pair_eq_pair] using eq

private theorem spine_length (b i : Nat) : (spine b i).length = 9 := by
  by_cases same : b = 0 <;> simp [spine,spineSites,same]

private theorem spine_chain {f : CNF Nat} {c : Clause Nat} {i : Nat} (hc : (c,i) ∈ f.zipIdx)
    (wide : c.length = 3) (b : Nat) : (spine b i).IsChain (fun u v => adjacent (compactAttack f) u v = true) := by
  obtain ⟨p0,q0,r0⟩ := stage_path hc (j := 0) (by omega)
  obtain ⟨p1,q1,r1⟩ := stage_path hc (j := 1) (by omega)
  obtain ⟨p2,q2,r2⟩ := stage_path hc (j := 2) (by omega)
  by_cases same : b = 0 <;>
    simp [spine,spineSites,same,List.isChain_cons,p0,q0,r0,p1,q1,r1,p2,q2,r2]

private theorem spine_inner {f : CNF Nat} {c : Clause Nat} {i b : Nat} {t : PalettePaths.Trio}
    (hc : (c,i) ∈ f.zipIdx) (width : c.length = 3) (hb : b < 2) (atBase : t.2.2 = paletteVertex b)
    (tri : Triangle (compactAttack f,t)) : spine b i ⊆ inner (compactAttack f,t) := by
  intro x hx
  obtain ⟨⟨j,r⟩,whereAt,rfl⟩ := List.mem_map.mp hx
  have coordinates : j ≤ 3 ∧ r ≤ 2 ∧ (j = 0 → r = 2) ∧ (j,r) ≠ (if b = 0 then 0 else 3,2) := by
    by_cases same : b = 0 <;> simp only [spineSites,same,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at whereAt ⊢
    all_goals rcases whereAt with h | h | h | h | h | h | h | h | h <;> cases h <;> decide
  have present : gadgetVertex i j r ∈ (compactAttack f).1 := by
    cases j with
    | zero => simpa only [coordinates.2.2.1 rfl] using
        (represented_vertices (terminal_adjacent hc).1).1
    | succ j =>
      have small : j < c.length := by have limit := coordinates.1; omega
      obtain ⟨_,a,b⟩ := stage_path hc small
      have role := coordinates.2.1
      interval_cases r
      · exact (represented_vertices a).1
      · exact (represented_vertices a).2
      · exact (represented_vertices b).2
  have off : adjacent (compactAttack f) (paletteVertex b) (gadgetVertex i j r) = false := by
    apply Bool.eq_false_iff.mpr
    intro touched
    obtain ⟨d,k,hd,equal⟩ := wire_colour_neighbour hb (gadget_not_palette i j r)
      ((adjacent_symm ..).trans touched)
    have owner : i = k := by simpa [terminal] using congrArg clauseOwner equal
    subst k
    have hc' : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
    have hd' : f[i]? = some d := List.mem_zipIdx_iff_getElem?.mp hd
    have same := Option.some.inj (hc'.symm.trans hd')
    subst d
    apply coordinates.2.2.2
    simpa [terminal,gadgetVertex,Nat.pair_eq_pair,width] using equal
  apply inner_of_no_neighbour tri present (fun eq => gadget_not_palette i j r b (eq.trans atBase))
  change adjacent (compactAttack f) t.2.2 (gadgetVertex i j r) = false
  rwa [atBase]

private theorem chain_in_piece {p : Input} {root x : Nat} {tail : List Nat}
    (first : x ∈ piece p root) (placed : x :: tail ⊆ inner p)
    (chain : (x :: tail).IsChain (fun u v => adjacent p.1 u v = true)) : x :: tail ⊆ piece p root := by
  induction tail generalizing x with
  | nil => simpa using first
  | cons y rest ih =>
    obtain ⟨edge,remaining⟩ := List.isChain_cons.mp chain
    have next := piece_follow first (placed (by simp)) (edge y (by simp))
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact first
    · exact ih next (fun _ h => placed (List.mem_cons_of_mem _ h)) remaining later

theorem nonbase_palette_has_large_piece {f : CNF Nat} {c : Clause Nat} {i b : Nat} {t : PalettePaths.Trio}
    (hc : (c,i) ∈ f.zipIdx) (width : c.length = 3) (hb : b < 2) (atBase : t.2.2 = paletteVertex b)
    (tri : Triangle (compactAttack f,t)) : ∃ r ∈ pieces (compactAttack f,t),8 < r.length := by
  let p : Input := (compactAttack f,t)
  have members := spine_inner hc width hb atBase tri
  have path := spine_chain hc width b
  have unique := spine_nodup b i
  have size := spine_length b i
  cases eq : spine b i with
  | nil => simp [eq] at size
  | cons x tail =>
    rw [eq] at members path unique size
    have live : x ∈ inner p := members List.mem_cons_self
    have contained : x :: tail ⊆ piece p x := chain_in_piece (piece_root live) members path
    exact ⟨piece p x,component_is_piece live,by have count := unique.length_le_of_subset contained; omega⟩

theorem palette_live_small {f : CNF Nat} {b : Nat} (live : paletteVertex b ∈ (compactAttack f).1) : b ≤ 2 := by
  have near := (List.mem_flatMap.mp (show paletteVertex b ∈
    (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2]) from live))
  obtain ⟨e,raw,endpoint⟩ := near
  rcases raw_cases raw with palette | ⟨v,_,edge⟩ | ⟨d,j,_,edge⟩
  · rcases palette with rfl | rfl | rfl <;> rcases List.mem_pair.mp endpoint with h | h <;>
      simp [paletteVertex,Nat.pair_eq_pair] at h <;> omega
  · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at edge
    rcases edge with rfl | rfl | rfl <;> rcases List.mem_pair.mp endpoint with h | h <;>
      simp [paletteVertex,literalVertex,Nat.pair_eq_pair] at h <;> omega
  · rcases clause_cases edge with (rfl | rfl | rfl | rfl) | ⟨l,k,_,stage⟩
    on_goal 5 =>
      simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at stage
      rcases stage with rfl | rfl | rfl | rfl | rfl
    all_goals rcases List.mem_pair.mp endpoint with h | h <;>
      simp [paletteVertex,gadgetVertex,literalVertex,Nat.pair_eq_pair] at h
    all_goals omega

theorem compact_base_rigid {f : CNF Nat} {t : PalettePaths.Trio} (tri : Triangle (compactAttack f,t))
    (many : 9 ≤ f.length) (nonempty : ∀ c ∈ f,0 < c.length) (ternary : ∃ c ∈ f,c.length = 3)
    (fits : ∀ r ∈ pieces (compactAttack f,t),r.length ≤ 8) :
    t.2.2 = paletteVertex 2 := by
  by_contra off
  by_cases seen : ∃ b,t.2.2 = paletteVertex b
  · obtain ⟨b,atBase⟩ := seen
    have live : paletteVertex b ∈ (compactAttack f).1 :=
      atBase ▸ tri.listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have small := palette_live_small live
    have low : b < 2 := Nat.lt_of_le_of_ne small (fun eq => off (eq ▸ atBase))
    obtain ⟨c,hc,width⟩ := ternary
    obtain ⟨i,hi,same⟩ := List.getElem_of_mem hc
    have row : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi,same])
    obtain ⟨r,hr,over⟩ := nonbase_palette_has_large_piece row width low atBase tri
    exact (Nat.not_lt_of_ge (fits r hr)) over
  · obtain ⟨r,hr,over⟩ := nonpalette_base_has_large_piece tri many nonempty (fun b eq => seen ⟨b,eq⟩)
    exact (Nat.not_lt_of_ge (fits r hr)) over

theorem compile_shape {p : Input} {m k : Nat} {s : CNF Nat} (hit : compile m k p = some s) :
    Triangle p ∧ ∀ r ∈ pieces p,capacity m k p r = true := by
  unfold compile at hit
  split at hit
  next check =>
    obtain ⟨tri,caps⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨triangle_test_exact.mp tri,List.all_eq_true.mp caps⟩
  next => contradiction

attribute [local irreducible] compactAttack in
theorem compile_pullback {f : CNF Nat} {h : Graph} {code : Nat → Nat} {t : PalettePaths.Trio}
    (img : AdjacencyImage (compactInput f).1 h code) {s : CNF Nat} {m k : Nat} (hit : compile m k (h,t) = some s) :
    ∃ u : PalettePaths.Trio, moved (compactAttack f,u) h code = (h,t) ∧ Triangle (compactAttack f,u) ∧
      ∀ r ∈ pieces (compactAttack f,u),capacity m k (compactAttack f,u) r = true := by
  obtain ⟨tri,fits⟩ := compile_shape hit
  obtain ⟨a,ha,eqA⟩ := (img.names t.1).mp (tri.listed List.mem_cons_self)
  obtain ⟨b,hb,eqB⟩ := (img.names t.2.1).mp (tri.listed (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨z,hz,eqZ⟩ := (img.names t.2.2).mp
    (tri.listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let p : Input := (compactAttack f,(a,b,z))
  have image : AdjacencyImage p.1 h code := img
  have oldTri : Triangle p := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      change x ∈ [a,b,z] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [ha,hb,hz]
    · have known : ([a,b,z].map code).Nodup := by
        change [code a,code b,code z].Nodup
        rw [← eqA,← eqB,← eqZ]
        exact tri.distinct
      exact known.of_map _
    · exact (img.edges a ha b hb).symm.trans (by rw [← eqA,← eqB]; exact tri.firstSecond)
    · exact (img.edges a ha z hz).symm.trans (by rw [← eqA,← eqZ]; exact tri.firstBase)
    · exact (img.edges b hb z hz).symm.trans (by rw [← eqB,← eqZ]; exact tri.secondBase)
  have movedEq : moved p h code = (h,t) := by
    change (h,(code a,code b,code z)) = (h,t)
    rw [← eqA,← eqB,← eqZ]
  refine ⟨(a,b,z),movedEq,oldTri,?_⟩
  have oldFits : ∀ r ∈ pieces p,capacity m k p r = true := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    have imageLive := (inner_image image oldTri).lower hx
    have imageFits : capacity m k (moved p h code) (piece (moved p h code) (code x)) = true := by
      rw [movedEq] at imageLive ⊢
      exact fits _ (component_is_piece imageLive)
    exact (capacity_image image oldTri m k x).symm.trans imageFits
  exact oldFits

theorem transported_compile_base_rigid {f : CNF Nat} {h : Graph} {code : Nat → Nat} {t : PalettePaths.Trio}
    (img : AdjacencyImage (compactInput f).1 h code) (many : 9 ≤ f.length)
    (nonempty : ∀ c ∈ f,0 < c.length) (ternary : ∃ c ∈ f,c.length = 3)
    {s : CNF Nat} {k : Nat} (hit : compile 8 k (h,t) = some s) : t.2.2 = code (paletteVertex 2) := by
  obtain ⟨u,movedEq,tri,fit⟩ := compile_pullback img hit
  have core := compact_base_rigid tri many nonempty ternary
    (fun r hr => of_decide_eq_true (Bool.and_eq_true_iff.mp (fit r hr)).1)
  exact (congrArg (fun p : Input => p.2.2.2) movedEq).symm.trans (congrArg code core)

theorem observed_summary_base_rigid {f : CNF Nat} (many : 9 ≤ f.length)
    (nonempty : ∀ c ∈ f,0 < c.length) (ternary : ∃ c ∈ f,c.length = 3)
    {s : CNF Nat} (hit : observedSummary f = some s) :
    ∃ h code t,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput f).1 = some h ∧
      AdjacencyImage (compactInput f).1 h code ∧ compile 8 3 (h,t) = some s ∧
      t.2.2 = code (paletteVertex 2) := by
  obtain ⟨h,code,found,img⟩ := observed_recovered_compact_image f
  have got : discover 8 3 h = some s := by simpa [observedSummary,graphSummary,found] using hit
  obtain ⟨t,_,selected⟩ := List.exists_of_findSome?_eq_some got
  exact ⟨h,code,t,found,img,selected,transported_compile_base_rigid img many nonempty ternary selected⟩

private def padding : CNF Nat :=
  List.replicate 9 [(0,true),(0,false),(0,true)]

private def explicitConflict : CNF Nat := [[(0,true)],[(0,false)]]

def noEmpty (f : CNF Nat) : Bool := f.all fun c => !c.isEmpty

def pad (f : CNF Nat) : CNF Nat := (if noEmpty f then f else explicitConflict) ++ padding

theorem pad_vars {f : CNF Nat} {x : Nat} (seen : x ∈ (pad f).vars) : x ∈ f.vars ∨ x = 0 := by
  rw [pad,CNF.vars_append] at seen
  rcases List.mem_append.mp seen with source | guards
  · cases check : noEmpty f
    · have baseVars : explicitConflict.vars = [0,0] := by decide
      exact .inr (by simpa [check,baseVars] using source)
    · exact .inl (by simpa [check] using source)
  · obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp guards
    have eq : r = [(0,true),(0,false),(0,true)] := (List.mem_replicate.mp hr).2
    simp only [eq,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hit
    rcases hit with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> exact .inr h

theorem pad_eval (f : CNF Nat) (a : Nat → Bool) : (pad f).eval a = f.eval a := by
  have stable : padding.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have eq : c = [(0,true),(0,false),(0,true)] := (List.mem_replicate.mp hc).2
    rw [eq]
    cases h : a 0 <;> simp [Clause.eval_cons,Literal.eval,h]
  rw [pad,CNF.eval_append,stable,Bool.and_true]
  cases checked : noEmpty f
  · have containsEmpty : ([] : Clause Nat) ∈ f := by
      by_contra absent
      have ready : noEmpty f = true := List.all_eq_true.mpr (fun c hc => by
        have ne : c ≠ [] := fun h => absent (h ▸ hc)
        cases c <;> simp_all)
      rw [checked] at ready
      contradiction
    have noSource : f.eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have impossible := (CNF.eval_eq_true_iff ..).mp yes [] containsEmpty
      simp at impossible
    rw [noSource]
    cases on : a 0 <;> simp [explicitConflict,CNF.eval_cons,Clause.eval_cons,Literal.eval,on]
  · simp

theorem pad_shape (f : CNF Nat) :
    9 ≤ (pad f).length ∧ (∀ c ∈ pad f,0 < c.length) ∧ ∃ c ∈ pad f,c.length = 3 := by
  have guard : padding.length = 9 := by decide
  refine ⟨by simp [pad,guard],?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with before | added
    · cases seen : noEmpty f
      · have conflict : c ∈ explicitConflict := by simpa [seen] using before
        rcases List.mem_pair.mp conflict with rfl | rfl <;> decide
      · have source : c ∈ f := by simpa [seen] using before
        have hit := List.all_eq_true.mp seen c source
        cases c <;> simp_all
    · have eq : c = [(0,true),(0,false),(0,true)] := (List.mem_replicate.mp added).2
      rw [eq]
      decide
  · exact ⟨[(0,true),(0,false),(0,true)],List.mem_append_right _ (by decide),rfl⟩

theorem pad_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ pad f,c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with before | added
  · cases seen : noEmpty f
    · have conflict : c ∈ explicitConflict := by simpa [seen] using before
      rcases List.mem_pair.mp conflict with rfl | rfl <;> decide
    · exact width c (by simpa [seen] using before)
  · have eq : c = [(0,true),(0,false),(0,true)] := (List.mem_replicate.mp added).2
    rw [eq]
    decide

private theorem no_empty_poly : ComputableInPolyTime noEmpty encCNF encBool := by
  let lit := encPair encNat encBool
  let row := encList lit
  have check := bool_not.comp (decide_eq' (length_list lit) (const (encOut := encUnary) 0))
  have agrees : ComputableInPolyTime (fun c : Clause Nat => !c.isEmpty) row encBool :=
    check.of_enc_eq (fun c => by cases c <;> rfl)
  exact allWithInput (encA := row) (encIn := encCNF)
    (test := fun (_ : CNF Nat) (c : Clause Nat) => !c.isEmpty) id' (agrees.comp (snd encCNF row))

theorem pad_poly : ComputableInPolyTime pad encCNF encCNF :=
  listAppend' (no_empty_poly.ite id' (const explicitConflict)) (const padding)

attribute [local irreducible] CrownSideRegularize.observedInput PalettePaths.condenseRegularized in
theorem padded_observation {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∃ s h code,observedSummary (pad f) = some s ∧ (s.Satisfiable ↔ f.Satisfiable) ∧
      PalettePaths.condenseRegularized (CrownSideRegularize.observedInput (pad f)).1 = some h ∧
      AdjacencyImage (compactInput (pad f)).1 h code ∧ discover 8 3 h = some s ∧
      ∀ t result,compile 8 3 (h,t) = some result → t.2.2 = code (paletteVertex 2) := by
  obtain ⟨s,hit⟩ := observed_summary_total (pad_width width)
  obtain ⟨h,code,recovered,img⟩ := observed_recovered_compact_image (pad f)
  have exactPad : (pad f).Satisfiable ↔ f.Satisfiable := by simp only [CNF.Satisfiable,pad_eval]
  obtain ⟨many,nonempty,ternary⟩ := pad_shape f
  exact ⟨s,h,code,hit,(observed_summary_exact hit).trans exactPad,recovered,img,
    by simpa [observedSummary,graphSummary,recovered] using hit,
    fun _ _ h => transported_compile_base_rigid img many nonempty ternary h⟩

def paddedSummaryOf (f : CNF Nat) : CNF Nat := (observedSummary (pad (toThreeSAT f))).getD [[]]

theorem padded_summary_exact (f : CNF Nat) : (paddedSummaryOf f).Satisfiable ↔ f.Satisfiable := by
  have width : ∀ c ∈ toThreeSAT f,c.length ≤ 3 := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    simpa using CNF.length_le_three_of_mem_to3CNF hr
  obtain ⟨s,_,_,hit,exactness,_⟩ := padded_observation width
  have normalize : (toThreeSAT f).Satisfiable ↔ f.Satisfiable :=
    ((and_iff_right width).symm.trans (mem_ThreeSAT_toThreeSAT_iff f))
  simpa [paddedSummaryOf,hit] using exactness.trans normalize

attribute [local irreducible] ComputableInPolyTime encOption observedSummary toThreeSAT pad in
theorem padded_summary_poly : ComputableInPolyTime paddedSummaryOf encCNF encCNF := by
  have generate := observed_summary_poly.comp (pad_poly.comp computableInPolyTime_toThreeSAT)
  exact optionGetDWithInput generate (const (encOut := encCNF) [[]])

def PaddedSummarySAT : Set (CNF Nat) := {s | (∃ f,paddedSummaryOf f = s) ∧ s.Satisfiable}

theorem padded_summary_np_hard : NPHard encCNF PaddedSummarySAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨paddedSummaryOf,padded_summary_poly,?_⟩
  intro f
  exact mem_SAT.trans ((and_iff_right ⟨f,rfl⟩).trans (padded_summary_exact f)).symm

private def wrongBase : PalettePaths.Trio := (paletteVertex 1,paletteVertex 2,paletteVertex 0)
private def triple : Clause Nat := [(0,true),(1,true),(2,true)]

theorem empty_allows_other_base : compile 8 3 (compactAttack [],wrongBase) = some [] := by decide +kernel

theorem one_triple_excludes_other_base : compile 8 3 (compactAttack [triple],wrongBase) = none := by
  cases run : compile 8 3 (compactAttack [triple],wrongBase) with
  | none => rfl
  | some s =>
    obtain ⟨tri,fits⟩ := compile_shape run
    have indexed : (triple,0) ∈ ([triple] : CNF Nat).zipIdx := by decide
    obtain ⟨r,live,tooLarge⟩ := nonbase_palette_has_large_piece indexed
      (by rfl : triple.length = 3) (b := 0) (by decide) rfl tri
    exact (Nat.not_lt_of_ge (of_decide_eq_true (Bool.and_eq_true_iff.mp (fits r live)).1) tooLarge).elim

end CanonicalResidual.ColourApexFold.PaletteBoundary.BaseRigidity
