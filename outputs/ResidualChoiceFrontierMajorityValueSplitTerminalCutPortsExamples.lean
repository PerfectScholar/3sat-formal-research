import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsDecision

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open Merge (Edges Arc Walk connected_exact walk_eq)
open SignedSharing (Form Triple rowHolds)

def tile (a : Nat) : Form := [(a,a+1,a+1),(a,0,0),(a+1,0,0),(a,a+1,1)]

def goodTiles : Query := (tile 2 ++ tile 4 ++ tile 6,0,1)

def badTiles : Query := (goodTiles.1 ++ [(2,1,1)],0,1)

theorem tiles_same_support : (support goodTiles.1).toFinset = (support badTiles.1).toFinset := by
  decide +kernel

private def tileQuery (bad : Bool) : Query := if bad then badTiles else goodTiles

private def pairs : Edges := [(2,3),(4,5),(6,7)]

private def byIndex (q : Query) : List Names :=
  let keys := interiorNames q.1 q.2
  (keys.map fun n => keys.filter fun x => x/2 == n/2).dedup

private theorem tile_partition (bad : Bool) : parts (tileQuery bad).1 (tileQuery bad).2 = byIndex (tileQuery bad) := by
  let q := tileQuery bad
  let g := interiorGraph q.1 q.2
  let keys := interiorNames q.1 q.2
  have graph : g.toFinset = pairs.toFinset := by cases bad <;> decide +kernel
  have memG {e : Nat × Nat} : e ∈ g ↔ e ∈ pairs := by
    rw [← List.mem_toFinset,graph,List.mem_toFinset]
  have bounded (x : Nat) (used : x ∈ keys) : 2 ≤ x ∧ x ≤ 7 := by
    have test : (keys.all fun n => 2 ≤ n && n ≤ 7) = true := by cases bad <;> decide +kernel
    have two := List.all_eq_true.mp test x used
    rw [Bool.and_eq_true] at two
    exact ⟨of_decide_eq_true two.1,of_decide_eq_true two.2⟩
  have reach (s x : Nat) (hs : s ∈ keys) (hx : x ∈ keys) : Walk g s x ↔ x/2 = s/2 := by
    constructor
    · intro trail
      have onEdge (e : Nat × Nat) (he : e ∈ g) : e.1/2 = e.2/2 := by
        have h := memG.mp he
        simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> decide
      exact (walk_eq (fun x => x/2) (fun a b arc => arc.elim (onEdge (a,b))
        (fun h => (onEdge (b,a) h).symm)) trail).symm
    · intro grouped
      by_cases same : x = s
      · rw [same]; exact .refl
      have facts : (s,x) ∈ pairs ∨ (x,s) ∈ pairs := by
        have low := bounded s hs
        have high := bounded x hx
        simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
        omega
      exact Relation.ReflTransGen.single (facts.imp memG.mpr memG.mpr)
  change (keys.map (flood g keys)).dedup = (keys.map fun n => keys.filter fun x => x/2 == n/2).dedup
  congr 1
  apply List.map_congr_left
  intro s hs
  unfold flood
  apply List.filter_congr
  intro x hx
  exact Bool.eq_iff_iff.mpr ((connected_exact ..).trans ((reach s x hs hx).trans beq_iff_eq.symm))

private theorem first_tile : decide (tile 2,0,1) = some true := by decide +kernel
private theorem second_tile : decide (tile 4,0,1) = some true := by decide +kernel
private theorem third_tile : decide (tile 6,0,1) = some true := by decide +kernel
private theorem failing_tile : decide (tile 2 ++ [(2,1,1)],0,1) = some false := by decide +kernel

theorem good_tiles_components : reports goodTiles = [some true,some true,some true] := by
  have partition : parts goodTiles.1 goodTiles.2 = byIndex goodTiles := tile_partition false
  have bodies : (byIndex goodTiles).map (body goodTiles.1) = [tile 2,tile 4,tile 6] := by decide +kernel
  unfold reports
  rw [partition]
  change (byIndex goodTiles).map ((fun f : Form => Branch.solve (f,goodTiles.2)) ∘ body goodTiles.1) = _
  rw [← List.map_map,bodies]
  exact congrArg₂ List.cons (Branch.solve_retains (Pivot.solve_retains first_tile))
    (congrArg₂ List.cons (Branch.solve_retains (Pivot.solve_retains second_tile))
      (congrArg₂ List.cons (Branch.solve_retains (Pivot.solve_retains third_tile)) rfl))

theorem bad_tiles_components : some false ∈ reports badTiles := by
  have partition : parts badTiles.1 badTiles.2 = byIndex badTiles := tile_partition true
  have included : tile 2 ++ [(2,1,1)] ∈ (byIndex badTiles).map (body badTiles.1) := by decide +kernel
  unfold reports
  rw [partition]
  change some false ∈ (byIndex badTiles).map ((fun f : Form => Branch.solve (f,badTiles.2)) ∘ body badTiles.1)
  rw [← List.map_map]
  exact List.mem_map.mpr ⟨_,included,Branch.solve_retains (Pivot.solve_retains failing_tile)⟩

theorem good_tiles_decided : componentSolve goodTiles = some true := by
  have ground : groundCheck goodTiles.1 goodTiles.2 = true := by decide +kernel
  simp [componentSolve,show goodTiles.2.1 ≠ goodTiles.2.2 by decide,ground,good_tiles_components,report]

theorem bad_tiles_decided : componentSolve badTiles = some false := by
  have ground : groundCheck badTiles.1 badTiles.2 = true := by decide +kernel
  have result := (report_false (reports badTiles)).mpr bad_tiles_components
  simpa [componentSolve,show badTiles.2.1 ≠ badTiles.2.2 by decide,ground] using result

private theorem good_tiles_pinned : Pinned goodTiles := (componentSound good_tiles_decided).mp rfl

theorem good_tiles_branch_fixed : Branch.pick goodTiles.1 goodTiles.2 (Branch.pivots goodTiles) = none := by
  apply (Branch.pick_none ..).mpr
  intro p _ r live
  let g := support goodTiles.1
  let primes := Branch.withoutVertex g p
  have arc {a b : Nat} (seen : (a,b) ∈ g) (off1 : a ≠ p) (off2 : b ≠ p) : Arc primes a b :=
    .inl (Branch.mem_withoutVertex.mpr ⟨seen,off1,off2⟩)
  have aEdges (i : Nat) (ordinary : i = 2 ∨ i = 4 ∨ i = 6) :
      (0,i) ∈ g ∧ (1,i) ∈ g ∧ (0,i+1) ∈ g ∧ (i,i+1) ∈ g := by
    rcases ordinary with rfl | rfl | rfl <;> decide +kernel
  have near (i : Nat) (ordinary : i = 2 ∨ i = 4 ∨ i = 6) :
      Branch.keep g (0,1) p i = true ∧ Branch.keep g (0,1) p (i+1) = true := by
    obtain ⟨a,b,c,d⟩ := aEdges i ordinary
    have low : i ≠ 0 := by omega
    have offA : Branch.keep g (0,1) p i = true := by
      by_cases pinned : i = p
      · exact (Branch.keep_exact ..).mpr (.inl pinned)
      by_cases zero : p = 0
      · subst p
        exact (Branch.keep_exact ..).mpr (.inr (.inr (Relation.ReflTransGen.single (arc b (by decide) low))))
      · exact (Branch.keep_exact ..).mpr (.inr (.inl (Relation.ReflTransGen.single (arc a (Ne.symm zero) pinned))))
    refine ⟨offA,?_⟩
    by_cases pinned : i+1 = p
    · exact (Branch.keep_exact ..).mpr (.inl pinned)
    by_cases zero : p = 0
    · subst p
      have one : Walk (Branch.withoutVertex g 0) 1 i := Relation.ReflTransGen.single (arc b (by decide) low)
      exact (Branch.keep_exact ..).mpr (.inr (.inr (one.tail (arc d low (by omega)))))
    · exact (Branch.keep_exact ..).mpr (.inr (.inl (Relation.ReflTransGen.single (arc c (Ne.symm zero) pinned))))
  have tested : ((Pivot.names goodTiles.1).all fun x => x ≤ 7) = true := by decide +kernel
  have keepName (x : Nat) (used : x ∈ Pivot.rowNames r) : Branch.keep g (0,1) p x = true := by
    have hx := of_decide_eq_true (List.all_eq_true.mp tested x (List.mem_flatMap.mpr ⟨r,live,used⟩))
    have casesName : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
    rcases casesName with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Branch.keep_first ..
    · exact Branch.keep_second ..
    · exact (near 2 (by decide)).1
    · exact (near 2 (by decide)).2
    · exact (near 4 (by decide)).1
    · exact (near 4 (by decide)).2
    · exact (near 6 (by decide)).1
    · exact (near 6 (by decide)).2
  exact (Branch.keepRow_exact ..).mpr
    ⟨keepName _ (by simp [Pivot.rowNames]),keepName _ (by simp [Pivot.rowNames]),keepName _ (by simp [Pivot.rowNames])⟩

theorem good_tiles_pivot_fixed : Pivot.pick goodTiles.1 goodTiles.2 = none := by
  decide +kernel

theorem good_tiles_cut_lower {marks : Edges} (cut : Cut goodTiles marks) : 3 ≤ marks.length := by
  let family : Finset Nat := {2,4,6}
  let pick (i : Nat) := if ((0,i) : Nat × Nat) ∈ marks then (0,i) else (1,i)
  have selected (i : Nat) (used : i ∈ family) : pick i ∈ marks := by
    unfold pick
    split
    · assumption
    · rename_i leftOff
      by_contra rightOff
      have idx : i = 2 ∨ i = 4 ∨ i = 6 := by simpa [family] using used
      have a : (0,i) ∈ support goodTiles.1 := by rcases idx with rfl | rfl | rfl <;> decide
      have b : (1,i) ∈ support goodTiles.1 := by rcases idx with rfl | rfl | rfl <;> decide
      have one := mem_remove.mpr ⟨a,leftOff⟩
      have two := mem_remove.mpr ⟨b,rightOff⟩
      have path : Walk (remove (support goodTiles.1) marks) 0 i := Relation.ReflTransGen.single (.inl one)
      exact cut.2.2 (path.tail (.inr two))
  have second (i : Nat) : (pick i).2 = i := by unfold pick; split <;> rfl
  have distinct : Set.InjOn pick (↑family : Set Nat) := by
    intro u _ v _ eq
    simpa only [second] using congrArg Prod.snd eq
  have card := Finset.card_le_card_of_injOn pick (s := family) (t := marks.toFinset)
    (fun i h => List.mem_toFinset.mpr (selected i h)) distinct
  have size : family.card = 3 := by decide
  rw [size] at card
  exact card.trans (List.toFinset_card_le marks)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem good_tiles_previous_declines : Branch.solve goodTiles = none := by
  let q := goodTiles
  let g := component (support q.1) q.2.1
  have no : finds q g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨marks,candidate,accepted⟩ := List.any_eq_true.mp h
    obtain ⟨included,small⟩ := (candidates_exact g marks).mp candidate
    obtain ⟨safe,away⟩ := (tests_exact q g marks).mp accepted
    have witness : Cut goodTiles marks :=
      ⟨fun _ used => component_subset _ _ (included used),safe,fun route => away (root_walk.mp route)⟩
    have lower := good_tiles_cut_lower witness
    omega
  have outside : oneException g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have trueResult : finds q g = true := finds_complete (q := q) h good_tiles_pinned
    rw [no] at trueResult
    exact Bool.noConfusion trueResult
  have noCut : decide q = none := by
    change decideView q g = none
    rw [decideView,no,outside] <;> rfl
  have stepBranch : Branch.step q.2 (Branch.pivots q) q.1 = q.1 := by
    change Branch.step goodTiles.2 (Branch.pivots goodTiles) goodTiles.1 = goodTiles.1
    rw [Branch.step,good_tiles_branch_fixed] <;> rfl
  have stepPivot : Pivot.step q.2 q.1 = q.1 := by
    change Pivot.step goodTiles.2 goodTiles.1 = goodTiles.1
    rw [Pivot.step,good_tiles_pivot_fixed] <;> rfl
  have bcore : Branch.core q = q := by
    unfold Branch.core
    rw [Function.iterate_fixed stepBranch] <;> rfl
  have pcore : Pivot.core q = q := by
    unfold Pivot.core
    rw [Function.iterate_fixed stepPivot] <;> rfl
  have pivotNone : Pivot.solve q = none := by
    rw [Pivot.solve,pcore,noCut] <;> rfl
  change Branch.solve q = none
  rw [Branch.solve,bcore,pivotNone] <;> rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
