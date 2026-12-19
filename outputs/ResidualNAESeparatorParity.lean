import ResidualNAESeparatorGluing

/-! A one-name separator is impossible. A two-name separator has opposed parity relations. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

private theorem has_edge {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a) : edges.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  subst edges
  exact bad ⟨fun _ => false,by simp [Coloring]⟩

private theorem colour_each_patch {edges : Hypergraph} {boundary first second : Finset Nat}
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    (left : first ∈ cutBlocks edges boundary) (right : second ∈ cutBlocks edges boundary)
    (different : first ≠ second) :
    ∀ side ∈ cutBlocks edges boundary, ∃ a, Coloring (patch edges side) a := by
  intro side present
  by_cases eq : side = first
  · subst side
    exact patch_colourable minimal left right different
  · exact patch_colourable minimal present left eq

private theorem singleton_models {edges : Hypergraph} (live : ∃ a, Coloring edges a)
    (v : Nat) (target : Nat → Bool) : BoundaryModel edges {v} target := by
  obtain ⟨a,model⟩ := live
  by_cases eq : a v = target v
  · exact ⟨a,fun _ h => (Finset.mem_singleton.mp h).symm ▸ eq,model⟩
  · refine ⟨fun u => !a u,?_,complement_colouring model⟩
    intro u hu
    have same : u = v := Finset.mem_singleton.mp hu
    subst u
    cases ha : a v <;> cases ht : target v <;> simp_all

theorem singleton_cut_blocks {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (v : Nat) :
    cutBlocks edges {v} = {CanonicalResidual.vars (colourKey edges) \ {v}} := by
  obtain ⟨e,he⟩ := has_edge bad
  obtain ⟨side,listed,_⟩ := patches_cover size (boundary := {v}) (by simp) e he
  have only : cutBlocks edges {v} = {side} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨listed,?_⟩
    intro other appears
    by_contra distinct
    apply bad
    have colours := colour_each_patch minimal appears listed distinct
    obtain ⟨a,_,model⟩ := (boundary_glue size (boundary := {v}) (by simp) (fun _ => false)).mpr
      (fun s hs => singleton_models (colours s hs) v _)
    exact ⟨a,model⟩
  have union := Components.blocks_union (BatchSeparators.shadow (colourKey edges) {v})
  change (cutBlocks edges {v}).biUnion id =
    CanonicalResidual.vars (BatchSeparators.shadow (colourKey edges) {v}) at union
  rw [only,BatchSeparators.vars_shadow] at union
  have same : side = CanonicalResidual.vars (colourKey edges) \ {v} := by simpa using union
  exact only.trans (congrArg (fun s : Finset Nat => ({s} : Finset (Finset Nat))) same)

theorem singleton_not_balanced {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) {v : Nat}
    (active : v ∈ CanonicalResidual.vars (colourKey edges)) :
    ¬ BatchSeparators.Balanced (colourKey edges) {v} := by
  intro balanced
  let all := CanonicalResidual.vars (colourKey edges)
  have listed : all \ {v} ∈ cutBlocks edges {v} := by
    rw [singleton_cut_blocks size bad minimal]
    exact Finset.mem_singleton_self _
  have half := balanced _ listed
  change 2*(all \ {v}).card ≤ all.card at half
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr active),Finset.card_singleton] at half
  obtain ⟨e,he⟩ := has_edge bad
  have included : e ⊆ all := by
    intro w hw
    change w ∈ CanonicalResidual.vars (colourKey edges)
    rw [vars_colourKey]
    exact Finset.mem_biUnion.mpr ⟨e,he,hw⟩
  have count := Finset.card_le_card included
  rw [size e he] at count
  dsimp [all] at half count
  omega

theorem choose_one_declines {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    BatchSeparators.choose (colourKey edges) 1 = none := by
  apply List.find?_eq_none.mpr
  intro D used
  obtain ⟨sub,pos,limit⟩ := BatchSeparators.candidate_spec.mp used
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
  simp [singleton_not_balanced size bad minimal (sub (Finset.mem_singleton_self _))]

def AllowsParity (edges : Hypergraph) (x y : Nat) (b : Bool) : Prop :=
  ∃ a, Coloring edges a ∧ (a x == a y) = b

private theorem parity_models {edges : Hypergraph} {x y : Nat} {target : Nat → Bool}
    (allows : AllowsParity edges x y (target x == target y)) :
    BoundaryModel edges {x,y} target := by
  obtain ⟨a,model,parity⟩ := allows
  let result (v : Nat) := if a x = target x then a v else !a v
  have good : Coloring edges result := by
    by_cases eq : a x = target x
    · simpa [result,eq] using model
    · simpa [result,eq] using complement_colouring model
  have atX : result x = target x := by
    cases h : a x <;> cases t : target x <;> simp [result,h,t]
  have atY : result y = target y := by
    cases h : a x <;> cases t : target x <;> cases k : a y <;> cases s : target y <;>
      simp [result,h,t,k,s] at parity ⊢
  refine ⟨result,fun v hv => ?_,good⟩
  rcases Finset.mem_insert.mp hv with rfl | tail
  · exact atX
  · obtain rfl := Finset.mem_singleton.mp tail
    exact atY

private theorem other_phase {b c : Bool} (diff : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

private theorem forced_parity {edges : Hypergraph} {x y : Nat} {b : Bool}
    (someColour : ∃ a, Coloring edges a) (refused : ¬ AllowsParity edges x y b)
    (target : Nat → Bool) :
    BoundaryModel edges {x,y} target ↔ (target x == target y) = !b := by
  constructor
  · rintro ⟨a,agree,model⟩
    apply other_phase
    intro equal
    apply refused
    refine ⟨a,model,?_⟩
    simpa only [agree x (by simp),agree y (by simp)] using equal
  · intro equal
    obtain ⟨a,model⟩ := someColour
    have different : (a x == a y) ≠ b := fun h => refused ⟨a,model,h⟩
    exact parity_models ⟨a,model,(other_phase different).trans equal.symm⟩

theorem two_name_opposition {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) {x y : Nat} (xy : x ≠ y)
    {first second : Finset Nat} (left : first ∈ cutBlocks edges {x,y})
    (right : second ∈ cutBlocks edges {x,y}) (apart : first ≠ second) :
    ∃ equalSide otherSide : Finset Nat, equalSide ≠ otherSide ∧
      cutBlocks edges {x,y} = {equalSide,otherSide} ∧
      (∀ a, BoundaryModel (patch edges equalSide) {x,y} a ↔ a x = a y) ∧
      (∀ a, BoundaryModel (patch edges otherSide) {x,y} a ↔ a x ≠ a y) := by
  classical
  let D : Finset Nat := {x,y}
  have coloured := colour_each_patch minimal left right apart
  have deny (b : Bool) : ∃ s ∈ cutBlocks edges D, ¬ AllowsParity (patch edges s) x y b := by
    by_contra none
    let target (v : Nat) := if v = y then b else true
    have parity : (target x == target y) = b := by cases b <;> simp [target,xy]
    have each (s : Finset Nat) (hs : s ∈ cutBlocks edges D) :
        BoundaryModel (patch edges s) D target := by
      apply parity_models
      rw [parity]
      by_contra skipped
      exact none ⟨s,hs,skipped⟩
    obtain ⟨w,_,model⟩ := (boundary_glue size (boundary := D) (by simp [D,xy]) target).mpr each
    exact bad ⟨w,model⟩
  obtain ⟨equalSide,eList,noOdd⟩ := deny false
  obtain ⟨otherSide,oList,noEven⟩ := deny true
  have eColours := coloured equalSide eList
  have oColours := coloured otherSide oList
  have different : equalSide ≠ otherSide := by
    intro same
    obtain ⟨a,model⟩ := eColours
    cases h : a x == a y
    · exact noOdd ⟨a,model,h⟩
    · exact noEven ⟨a,same ▸ model,h⟩
  have all : cutBlocks edges D = {equalSide,otherSide} := by
    ext s
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro present
      by_contra neither
      have neEq : equalSide ≠ s := fun equal => neither (Or.inl equal.symm)
      have neOther : otherSide ≠ s := fun equal => neither (Or.inr equal.symm)
      obtain ⟨e,located⟩ := patch_nonempty present
      obtain ⟨w,model⟩ := minimal e (patch_subset _ _ located)
      have within (side : Finset Nat) (listed : side ∈ cutBlocks edges D) (different : side ≠ s) :
          Coloring (patch edges side) w := by
        intro q hq
        have apart := patches_disjoint listed present different
        have notLast : q ≠ e := fun eq => Finset.disjoint_left.mp apart (eq ▸ hq) located
        exact model q (Finset.mem_erase.mpr ⟨notLast,patch_subset _ _ hq⟩)
      cases h : w x == w y
      · exact noOdd ⟨w,within equalSide eList neEq,h⟩
      · exact noEven ⟨w,within otherSide oList neOther,h⟩
    · rintro (rfl | rfl)
      · exact eList
      · exact oList
  refine ⟨equalSide,otherSide,different,all,?_,?_⟩
  · intro a
    simpa using forced_parity eColours noOdd a
  · intro a
    simpa using forced_parity oColours noEven a

theorem selected_two_name_opposition {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    (large : 5 ≤ (CanonicalResidual.vars (colourKey edges)).card) {D : Finset Nat}
    (picked : BatchSeparators.choose (colourKey edges) 2 = some D) :
    ∃ x y : Nat, x ≠ y ∧ D = {x,y} ∧
      ∃ equalSide otherSide : Finset Nat, equalSide ≠ otherSide ∧
        cutBlocks edges D = {equalSide,otherSide} ∧
        (∀ a, BoundaryModel (patch edges equalSide) D a ↔ a x = a y) ∧
        (∀ a, BoundaryModel (patch edges otherSide) D a ↔ a x ≠ a y) := by
  obtain ⟨⟨active,positive,limit⟩,valid⟩ := BatchSeparators.choose_spec picked
  have pair : D.card = 2 := by
    by_contra different
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
    exact singleton_not_balanced size bad minimal (active (Finset.mem_singleton_self v)) valid
  have two : 1 < (cutBlocks edges D).card := by
    obtain ⟨e,he⟩ := has_edge bad
    obtain ⟨side,listed,_⟩ := patches_cover size (by omega : D.card ≤ 2) e he
    by_contra bound
    have one : (cutBlocks edges D).card = 1 := by
      have nonempty := Finset.card_pos.mpr (show (cutBlocks edges D).Nonempty from ⟨side,listed⟩)
      omega
    obtain ⟨only,all⟩ := Finset.card_eq_one.mp one
    have union := Components.blocks_union (BatchSeparators.shadow (colourKey edges) D)
    change (cutBlocks edges D).biUnion id =
      CanonicalResidual.vars (BatchSeparators.shadow (colourKey edges) D) at union
    rw [all,BatchSeparators.vars_shadow] at union
    have same : only = CanonicalResidual.vars (colourKey edges) \ D := by simpa using union
    have listedOnly : only ∈ cutBlocks edges D := by simp [all]
    have half := valid only listedOnly
    rw [same,Finset.card_sdiff_of_subset active,pair] at half
    omega
  obtain ⟨x,y,different,rfl⟩ := Finset.card_eq_two.mp pair
  obtain ⟨first,left,second,right,apart⟩ := Finset.one_lt_card.mp two
  exact ⟨x,y,different,rfl,two_name_opposition size bad minimal different left right apart⟩

theorem two_name_side_exceeds_projection_cap {edges : Hypergraph} (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (k+2)) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) {x y : Nat} (xy : x ≠ y)
    {side : Finset Nat} (listed : side ∈ cutBlocks edges {x,y}) : k < side.card := by
  by_contra tooSmall
  have noLeaf e he v hv := no_leaf_of_minimal_noncolorable edges size bad minimal (e := e) he (v := v) hv
  apply no_small_two_terminal_region edges k size expand noLeaf (x,y) side.toList
  have off (v : Nat) (on : v ∈ ({x,y} : Finset Nat)) : v ∉ side.toList :=
    fun seen => block_off listed (Finset.mem_toList.mp seen) on
  obtain ⟨p,onSide⟩ := Components.block_nonempty listed
  have notEmpty : side.toList ≠ [] := by
    intro empty
    have present := Finset.mem_toList.mpr onSide
    rw [empty] at present
    exact List.not_mem_nil present
  refine ⟨xy,off x (by simp),off y (by simp),notEmpty,?_,?_,?_⟩
  · intro v hv
    have active := Components.block_within listed (Finset.mem_toList.mp hv)
    rw [BatchSeparators.vars_shadow,vars_colourKey] at active
    obtain ⟨e,he,there⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp active).1
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨row e true,
      mem_encode.mpr ⟨e,he,true,rfl⟩,true,mem_row.mpr ⟨there,rfl⟩⟩)
  · simpa using (Nat.le_of_not_gt tooSmall)
  · intro r seen l hl
    obtain ⟨source,hit,hLit,within⟩ := TwoTerminal.mem_local.mp seen
    obtain ⟨e,he,sign,rfl⟩ := mem_encode.mp source
    have inPatch : e ∈ patch edges side :=
      Finset.mem_filter.mpr ⟨he,hit.1,(mem_row.mp hLit).1,Finset.mem_toList.mp within⟩
    have allowed := Finset.mem_union.mp (patch_scope listed inPatch (mem_row.mp hl).1)
    rcases allowed with bound | inside
    · exact Or.inr (by simpa using bound)
    · exact Or.inl (Finset.mem_toList.mpr inside)

theorem entry_with_one_name_budget (k cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (large : 16 ≤ edges.card)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    TwoTerminal.decideWithProjection k 1 cap (encode edges) =
      BalancedComponents.solvePiece cap (CanonicalResidual.vars (colourKey edges)).card (colourKey edges) := by
  rw [entry_reaches_one_piece k 1 cap size expand large bad minimal]
  change BatchSeparators.solvePiece 1 cap (CanonicalResidual.vars (colourKey edges)).card (colourKey edges) = _
  cases n : (CanonicalResidual.vars (colourKey edges)).card <;>
    simp [BatchSeparators.solvePiece,choose_one_declines size bad minimal,n]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.singleton_cut_blocks
#print axioms CanonicalResidual.NAE.choose_one_declines
#print axioms CanonicalResidual.NAE.two_name_opposition
#print axioms CanonicalResidual.NAE.selected_two_name_opposition
#print axioms CanonicalResidual.NAE.two_name_side_exceeds_projection_cap
#print axioms CanonicalResidual.NAE.entry_with_one_name_budget
