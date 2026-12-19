import ResidualProbeSharedSeedPairCoverRookInducedClaw
import ResidualProbeSharedSeedPairCoverFactoredClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding

open DoubleCover.Tie.FixedPoint (Adjoins)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (representative representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk Arc)

def hubCount (w : Nat) : Nat := w+1
def armCount (w : Nat) : Nat := w+2
def center (w i : Nat) : Nat := hubCount w + 4*i
def size (w : Nat) : Nat := center w (armCount w)
def lift (w x : Nat) : Nat := 2 * size w + x

def shifted (w : Nat) (g : Edges) : Edges := g.map (fun e => (lift w e.1,lift w e.2))
def arms (w : Nat) : Edges := (List.range (armCount w)).flatMap (fun i => RookInducedClaw.edges (center w i))
def guards (w : Nat) : Edges := (List.range (size w)).map (fun x => (x,size w+x))

def targetKeys (w : Nat) (g : Edges) : List Nat :=
  List.range' (hubCount w) (2*size w-hubCount w) ++ (vertices g).map (lift w)

def joins (w : Nat) (g : Edges) : Edges :=
  (List.range (hubCount w)).flatMap (fun h => (targetKeys w g).map (h, ·))

def graph (w : Nat) (g : Edges) : Edges := shifted w g ++ arms w ++ guards w ++ joins w g

theorem hub_le_size (w : Nat) : hubCount w ≤ size w := by simp [size,center]

theorem arm_scope {w i x : Nat} (iSmall : i < armCount w) (h : x ∈ RookInducedClaw.names (center w i)) :
    hubCount w ≤ x ∧ x < size w := by
  have pos := RookInducedClaw.mem_names.mp h
  unfold size center at *
  omega

private theorem arm_index {w i x : Nat} (h : x ∈ RookInducedClaw.names (center w i)) :
    (x-hubCount w)/4 = i := by
  have interval := RookInducedClaw.mem_names.mp h
  unfold center at interval
  omega

theorem mem_targets {w x : Nat} {g : Edges} :
    x ∈ targetKeys w g ↔
      (hubCount w ≤ x ∧ x < 2*size w) ∨ ∃ v ∈ vertices g, lift w v = x := by
  have bound := hub_le_size w
  simp only [targetKeys,List.mem_append,List.mem_range'_1,List.mem_map]
  rw [show hubCount w+(2*size w-hubCount w) = 2*size w by omega]

theorem mem_graph {w : Nat} {g : Edges} {e : Nat × Nat} :
    e ∈ graph w g ↔
      (∃ p ∈ g, (lift w p.1,lift w p.2) = e) ∨
      (∃ i < armCount w, e ∈ RookInducedClaw.edges (center w i)) ∨
      (∃ x < size w, (x,size w+x) = e) ∨
      (∃ h < hubCount w, ∃ x ∈ targetKeys w g, (h,x) = e) := by
  simp only [graph,shifted,arms,guards,joins,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range,or_assoc]

theorem shifted_edge {w : Nat} {g : Edges} {e : Nat × Nat} (he : e ∈ g) :
    (lift w e.1,lift w e.2) ∈ graph w g := mem_graph.mpr (.inl ⟨e,he,rfl⟩)

theorem guard_edge {w x : Nat} {g : Edges} (hx : x < size w) : (x,size w+x) ∈ graph w g :=
  mem_graph.mpr (.inr (.inr (.inl ⟨x,hx,rfl⟩)))

theorem arm_edge {w i : Nat} {g : Edges} {e : Nat × Nat} (iSmall : i < armCount w)
    (he : e ∈ RookInducedClaw.edges (center w i)) : e ∈ graph w g :=
  mem_graph.mpr (.inr (.inl ⟨i,iSmall,he⟩))

theorem mem_vertices_graph {w x : Nat} {g : Edges} :
    x ∈ vertices (graph w g) ↔ x < 2*size w ∨ ∃ v ∈ vertices g, lift w v = x := by
  constructor
  · intro hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp hx
    rcases mem_graph.mp he with ⟨p,hp,rfl⟩ | ⟨i,hi,arm⟩ | ⟨a,ha,rfl⟩ | ⟨h,hh,v,hv,rfl⟩
    · exact .inr (side.elim
        (fun eq => ⟨p.1,vertices_iff.mpr ⟨p,hp,.inl rfl⟩,eq.symm⟩)
        (fun eq => ⟨p.2,vertices_iff.mpr ⟨p,hp,.inr rfl⟩,eq.symm⟩))
    · obtain ⟨left,right⟩ := RookInducedClaw.edge_names arm
      have l := (arm_scope hi left).2
      have r := (arm_scope hi right).2
      exact .inl (side.elim (fun eq => by omega) (fun eq => by omega))
    · exact .inl (side.elim (fun eq => by dsimp at eq; omega) (fun eq => by dsimp at eq; omega))
    · have rise := hub_le_size w
      rcases side with left | right
      · exact .inl (by dsimp at left; omega)
      · rcases mem_targets.mp hv with old | new
        · exact .inl (by dsimp at right; omega)
        · exact .inr (right.symm ▸ new)
  · rintro (small | ⟨v,hv,rfl⟩)
    · by_cases cheap : x < size w
      · exact vertices_iff.mpr ⟨_,guard_edge cheap,.inl rfl⟩
      · have mate : x = size w + (x-size w) := by omega
        have smallMate : x-size w < size w := by omega
        exact vertices_iff.mpr ⟨_,guard_edge smallMate,.inr mate⟩
    · obtain ⟨e,he,side⟩ := vertices_iff.mp hv
      exact vertices_iff.mpr ⟨_,shifted_edge he,side.imp (congrArg (lift w)) (congrArg (lift w))⟩

theorem join_edge {w h x : Nat} {g : Edges} (hub : h < hubCount w)
    (live : x ∈ vertices (graph w g)) (outside : hubCount w ≤ x) :
    (h,x) ∈ graph w g := by
  refine mem_graph.mpr (.inr (.inr (.inr ⟨h,hub,x,mem_targets.mpr ?_,rfl⟩)))
  exact (mem_vertices_graph.mp live).imp (And.intro outside) id

private theorem arm_edge_only {w i j x y : Nat} {g : Edges}
    (hi : i < armCount w) (hj : j < armCount w)
    (xIn : x ∈ RookInducedClaw.names (center w i)) (yIn : y ∈ RookInducedClaw.names (center w j))
    (hit : (x,y) ∈ graph w g) :
    i = j ∧ (x,y) ∈ RookInducedClaw.edges (center w i) := by
  have xScope := arm_scope hi xIn
  have yScope := arm_scope hj yIn
  rcases mem_graph.mp hit with ⟨p,_,same⟩ | ⟨k,_,there⟩ | ⟨u,_,same⟩ | ⟨h,hh,v,_,same⟩
  · have bad := congrArg Prod.fst same
    unfold lift at bad
    omega
  · obtain ⟨left,right⟩ := RookInducedClaw.edge_names there
    have ik : i = k := (arm_index xIn).symm.trans (arm_index left)
    have jk : j = k := (arm_index yIn).symm.trans (arm_index right)
    exact ⟨ik.trans jk.symm,ik.symm ▸ there⟩
  · have bad := congrArg Prod.snd same
    dsimp at bad
    omega
  · have bad := congrArg Prod.fst same
    dsimp at bad
    omega

private theorem arms_separate {w i j : Nat} {g : Edges}
    (hi : i < armCount w) (hj : j < armCount w) (diff : i ≠ j) :
    ∀ x ∈ RookInducedClaw.names (center w i), ∀ y ∈ RookInducedClaw.names (center w j),
      x ≠ y ∧ ¬ Adjoins (graph w g) x y := by
  intro x hx y hy
  refine ⟨fun eq => diff ((arm_index hx).symm.trans (eq ▸ arm_index hy)),?_⟩
  rintro (forward | back)
  · exact diff (arm_edge_only hi hj hx hy forward).1
  · exact diff (arm_edge_only hj hi hy hx back).1.symm

private theorem survives_inside {w i : Nat} {g : Edges} {region : List Nat}
    (iSmall : i < armCount w) (kept : RookInducedClaw.names (center w i) ⊆ region) :
    RookInducedClaw.Occurs (CoverPlateau.inner (graph w g) region) (center w i) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨left,right⟩ := RookInducedClaw.edge_names he
    exact CoverPlateau.mem_inner.mpr ⟨arm_edge iSmall he,kept left,kept right⟩
  · intro x hx y hy xAbove yAbove _ hit
    have absent {a b : Nat} (ha : a ∈ RookInducedClaw.names (center w i))
        (hb : b ∈ RookInducedClaw.names (center w i)) (above : center w i < a)
        (h : (a,b) ∈ CoverPlateau.inner (graph w g) region) : False := by
      have arm := (arm_edge_only iSmall iSmall ha hb (CoverPlateau.mem_inner.mp h).1).2
      simp [RookInducedClaw.edges] at arm
      omega
    exact hit.elim (absent hx hy xAbove) (absent hy hx yAbove)

private theorem border_leaves_hub {w : Nat} {border : List Nat} (small : border.length ≤ w) :
    ∃ h < hubCount w, h ∉ border := by
  by_contra lacks
  have sub : Finset.range (hubCount w) ⊆ border.toFinset := by
    intro h hh
    by_contra missing
    exact lacks ⟨h,Finset.mem_range.mp hh,fun present => missing (List.mem_toFinset.mpr present)⟩
  have fit := Finset.card_le_card sub
  rw [Finset.card_range] at fit
  exact (Nat.not_succ_le_self w) (fit.trans ((List.toFinset_card_le _).trans small))

private theorem border_leaves_arms {w : Nat} {border : List Nat} (small : border.length ≤ w) :
    ∃ i < armCount w, ∃ j < armCount w, i ≠ j ∧
      (∀ x ∈ RookInducedClaw.names (center w i), x ∉ border) ∧
      (∀ y ∈ RookInducedClaw.names (center w j), y ∉ border) := by
  let hit := (border.map fun x => (x-hubCount w)/4).toFinset
  let free := Finset.range (armCount w) \ hit
  have used := List.toFinset_card_le (border.map fun x => (x-hubCount w)/4)
  rw [List.length_map] at used
  have bound : hit.card ≤ w := used.trans small
  have total := Finset.card_sdiff_add_card_inter (Finset.range (armCount w)) hit
  have overlap : (Finset.range (armCount w) ∩ hit).card ≤ hit.card :=
    Finset.card_le_card Finset.inter_subset_right
  have many : 1 < free.card := by
    rw [Finset.card_range] at total
    change free.card + (Finset.range (armCount w) ∩ hit).card = w+2 at total
    omega
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp many
  have away {k : Nat} (hk : k ∈ free) (x : Nat) (hx : x ∈ RookInducedClaw.names (center w k)) :
      x ∉ border := by
    intro present
    have seen : (x-hubCount w)/4 ∈ hit := List.mem_toFinset.mpr (List.mem_map_of_mem present)
    exact (Finset.mem_sdiff.mp hk).2 ((arm_index hx) ▸ seen)
  exact ⟨i,Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1,j,
    Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1,diff,away hi,away hj⟩

private def survivors (w : Nat) (g : Edges) (border : List Nat) : List Nat :=
  (vertices (graph w g)).filter fun x => !border.contains x

private theorem mem_survivors {w x : Nat} {g : Edges} {border : List Nat} :
    x ∈ survivors w g border ↔ x ∈ vertices (graph w g) ∧ x ∉ border := by simp [survivors]

private theorem retained_arm {w i : Nat} {g : Edges} {border : List Nat} (iSmall : i < armCount w)
    (untouched : ∀ x ∈ RookInducedClaw.names (center w i), x ∉ border) :
    RookInducedClaw.names (center w i) ⊆ survivors w g border := by
  intro x hx
  have high := (arm_scope iSmall hx).2
  exact mem_survivors.mpr ⟨mem_vertices_graph.mpr (.inl (by omega)),untouched x hx⟩

private theorem connected_interior {w : Nat} {g : Edges} {border : List Nat} (small : border.length ≤ w) :
    let live := survivors w g border
    let inside := CoverPlateau.inner (graph w g) live
    (∀ x, x ∈ vertices inside ↔ x ∈ live) ∧ Components.split inside = [inside] := by
  let live := survivors w g border
  let inside := CoverPlateau.inner (graph w g) live
  obtain ⟨h,hHub,hKept⟩ := border_leaves_hub small
  obtain ⟨i,hi,_,_,_,iKept,_⟩ := border_leaves_arms small
  let c := center w i
  have cIn : c ∈ RookInducedClaw.names (center w i) := by simp [c,RookInducedClaw.names]
  have cLive : c ∈ live := retained_arm hi iKept cIn
  have cNotHub := (arm_scope hi cIn).1
  have hLive : h ∈ live := mem_survivors.mpr ⟨mem_vertices_graph.mpr (.inl (by
    have := hub_le_size w
    omega)),hKept⟩
  have link {r x : Nat} (hub : r < hubCount w) (rIn : r ∈ live) (xIn : x ∈ live) (outside : hubCount w ≤ x) :
      (r,x) ∈ inside := CoverPlateau.mem_inner.mpr ⟨join_edge hub (mem_survivors.mp xIn).1 outside,rIn,xIn⟩
  have hToC := link hHub hLive cLive cNotHub
  have reach (x : Nat) (hx : x ∈ live) : x ∈ vertices inside ∧ Walk inside h x := by
    by_cases hub : x < hubCount w
    · have xToC := link hub hx cLive cNotHub
      exact ⟨vertices_iff.mpr ⟨_,xToC,.inl rfl⟩,
        (Relation.ReflTransGen.single (show Arc inside h c from .inl hToC)).trans
          (Relation.ReflTransGen.single (show Arc inside c x from .inr xToC))⟩
    · have hToX := link hHub hLive hx (Nat.le_of_not_gt hub)
      exact ⟨vertices_iff.mpr ⟨_,hToX,.inr rfl⟩,Relation.ReflTransGen.single (.inl hToX)⟩
  have present (x : Nat) (hx : x ∈ vertices inside) : x ∈ live := by
    obtain ⟨e,he,side⟩ := vertices_iff.mp hx
    have ends := (CoverPlateau.mem_inner.mp he).2
    exact side.elim (· ▸ ends.1) (· ▸ ends.2)
  exact ⟨fun x => ⟨present x,fun hx => (reach x hx).1⟩,
    RookInducedClaw.split_one (reach h hLive).1 (fun x hx => (reach x (present x hx)).2)⟩

theorem border_blocks_compiler {w : Nat} {g : Edges} {border : List Nat} (small : border.length ≤ w) :
    let region := survivors w g border
    let h := CoverPlateau.inner (graph w g) region
    CoverAdditive.parts (graph w g) region = [vertices h] ∧
      CoverPlateau.inner (graph w g) (vertices h) = h ∧ RookNestedCut.compile h = none := by
  let region := survivors w g border
  let h := CoverPlateau.inner (graph w g) region
  obtain ⟨keys,one⟩ := connected_interior (g := g) small
  have empty : CoverAdditive.isolated h region = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨keep,absent⟩ := CoverAdditive.mem_isolated.mp hx
    exact absent ((keys x).mpr keep)
  have agree : (vertices h).contains = region.contains := by
    funext x
    exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((keys x).trans List.contains_iff_mem.symm))
  obtain ⟨i,hi,j,hj,diff,left,right⟩ := border_leaves_arms small
  refine ⟨?_,?_,RookInducedClaw.compile_none (a := center w i) (b := center w j) one ?_ ?_ ?_⟩
  · change (Components.split h).map vertices ++ (CoverAdditive.isolated h region).map (fun x => [x]) = _
    have single : Components.split h = [h] := one
    rw [single,empty]
    rfl
  · change CoverPlateau.inner (graph w g) (vertices h) = CoverPlateau.inner (graph w g) region
    unfold CoverPlateau.inner
    apply List.filter_congr
    intro e _
    exact congrArg₂ (· && ·) (congrFun agree e.1) (congrFun agree e.2)
  · exact survives_inside hi (retained_arm hi left)
  · exact survives_inside hj (retained_arm hj right)
  · intro x hx y hy
    obtain ⟨diffNames,absent⟩ := arms_separate (g := g) hi hj diff x hx y hy
    exact ⟨diffNames,fun linked => absent (linked.imp
      (fun e => (CoverPlateau.mem_inner.mp e).1) (fun e => (CoverPlateau.mem_inner.mp e).1))⟩

theorem boundary_refuses {w : Nat} {g table : Edges} {b : Nat} {border : List Nat}
    (small : border.length ≤ w) :
    Partial.atBoundary ((graph w g,table),b) border = none := by
  let q := ((graph w g,table),b)
  let region := survivors w g border
  have unique : region.Nodup := (List.nodup_dedup _).filter _
  have dedup : region.dedup = region := List.dedup_eq_self.mpr unique
  obtain ⟨one,same,impossible⟩ := border_blocks_compiler (g := g) small
  change Partial.offer q region = none
  cases h : Partial.offer q region with
  | none => rfl
  | some out =>
    obtain ⟨_,p,part,price,built,_⟩ :=
      (Partial.offer_available q region).mp (Option.isSome_of_eq_some h)
    change p ∈ CoverAdditive.parts (graph w g) region.dedup at part
    rw [dedup,one] at part
    obtain rfl := List.mem_singleton.mp part
    unfold ProfitDemand.prepare at built
    change (RookNestedCut.compile (CoverPlateau.inner (graph w g) (vertices
      (CoverPlateau.inner (graph w g) region)))).bind _ = some price at built
    rw [same,impossible] at built
    contradiction

private theorem candidate_short {xs border : List Nat} {w : Nat}
    (h : border ∈ CoverPlateau.regions w xs) : border.length ≤ w := by
  induction w generalizing border with
  | zero =>
    have empty : border = [] := List.mem_singleton.mp h
    simp [empty]
  | succ w ih =>
    change border ∈ [] :: xs.flatMap (fun x => (CoverPlateau.regions w xs).map (x :: ·)) at h
    rcases List.mem_cons.mp h with rfl | found
    · exact Nat.zero_le _
    · obtain ⟨x,_,items⟩ := List.mem_flatMap.mp found
      obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp items
      exact Nat.succ_le_succ (ih hr)

theorem boundary_search_refuses (w : Nat) (g table : Edges) (b : Nat) :
    Partial.discover w ((graph w g,table),b) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro border here
  exact boundary_refuses (candidate_short here)

theorem closes_unchanged (w : Nat) (g table : Edges) (b : Nat) :
    close w ((graph w g,table),b) = ((graph w g,table),b) := by
  rw [close_eq]
  apply Function.iterate_fixed
  unfold tick step
  simp [boundary_search_refuses]

theorem disjoint_claws {w i j : Nat} {g : Edges}
    (hi : i < armCount w) (hj : j < armCount w) (different : i ≠ j) :
    ∀ x ∈ RookInducedClaw.names (center w i), ∀ y ∈ RookInducedClaw.names (center w j),
      x ≠ y ∧ ¬ Adjoins (graph w g) x y :=
  arms_separate hi hj different

theorem claw_inside {w i : Nat} {g : Edges} {region : List Nat}
    (small : i < armCount w) (kept : RookInducedClaw.names (center w i) ⊆ region) :
    RookInducedClaw.Occurs (CoverPlateau.inner (graph w g) region) (center w i) :=
  survives_inside small kept

theorem surviving_claws {w : Nat} {border : List Nat} (small : border.length ≤ w) :
    ∃ i < armCount w, ∃ j < armCount w, i ≠ j ∧
      (∀ x ∈ RookInducedClaw.names (center w i), x ∉ border) ∧
      (∀ y ∈ RookInducedClaw.names (center w j), y ∉ border) :=
  border_leaves_arms small

theorem boundary_candidate_length {xs border : List Nat} {w : Nat}
    (h : border ∈ CoverPlateau.regions w xs) : border.length ≤ w :=
  candidate_short h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding
