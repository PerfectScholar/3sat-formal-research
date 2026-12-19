import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGround

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround.Hubs

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 230000
attribute [local irreducible] learn normalize MixedRegion.pick MixedRegion.answer RegionPeel.core
  TwoSAT.solve

def rows : Form := [(0,1,2),(3,4,5)]

def hubs : List Nat := [6,7,8]

def spokes : CNF Nat := (Pivot.names rows).flatMap fun x => hubs.map fun h => [(x,true),(h,true)]

def pinnedBoard : CNF Nat := units (hubs.map fun h => (h,true)) ++ spokes

def withUnits : State := (pinnedBoard,rows)

def withoutUnits : State := (spokes,rows)

private theorem noHubRaw {x : Nat} (raw : x ∈ Pivot.names rows) : x ∉ hubs := by
  simp only [rows,hubs,Pivot.names,List.flatMap_cons,Pivot.rowNames,List.nil_append,
    List.cons_append,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at *
  omega

private theorem edge_mem {x h : Nat} (used : x ∈ Pivot.names rows) (hub : h ∈ hubs) :
    [(x,true),(h,true)] ∈ spokes :=
  List.mem_flatMap.mpr ⟨x,used,List.mem_map_of_mem hub⟩

private theorem spokes_width : ∀ c ∈ spokes,c.length ≤ 2 := by
  intro c member
  obtain ⟨x,_,found⟩ := List.mem_flatMap.mp member
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp found
  exact le_rfl

theorem with_width : Width withUnits := by
  intro c used
  rcases List.mem_append.mp used with forced | core
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp forced
    exact Nat.le_succ 1
  · exact spokes_width c core

theorem without_width : Width withoutUnits := spokes_width

private theorem spokeModel (a : Nat → Bool)
    (works : ∀ x ∈ Pivot.names rows,∀ h ∈ hubs,a x = true ∨ a h = true) :
    spokes.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨x,raw,member⟩ := List.mem_flatMap.mp used
  obtain ⟨h,hub,rfl⟩ := List.mem_map.mp member
  exact (works x raw h hub).elim
    (fun yes => (Cslib.Logic.PL.Clause.eval_eq_true_iff ..).mpr ⟨(x,true),by simp,yes⟩)
    (fun yes => (Cslib.Logic.PL.Clause.eval_eq_true_iff ..).mpr ⟨(h,true),by simp,yes⟩)

private theorem oneLow_spokes (v : Nat) : spokes.eval (· != v) = true := by
  apply spokeModel
  intro x raw h hub
  by_cases hit : x = v
  · have apart : h ≠ v := fun same => noHubRaw raw (hit.symm ▸ (same ▸ hub))
    exact .inr (bne_iff_ne.mpr apart)
  · exact .inl (bne_iff_ne.mpr hit)

private theorem pinnedModel (a : Nat → Bool) (fixed : ∀ h ∈ hubs,a h = true) :
    pinnedBoard.eval a = true := by
  rw [pinnedBoard,CNF.eval_append,Bool.and_eq_true,units_exact]
  refine ⟨?_,spokeModel a (fun _ _ h hh => .inr (fixed h hh))⟩
  intro l known
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp known
  exact fixed h hh

theorem pinned_units_exact (l : Literal Nat) :
    l ∈ learn withUnits.1 ↔ l.1 ∈ hubs ∧ l.2 = true := by
  rw [learn_exact with_width]
  constructor
  · rintro ⟨_,forced⟩
    have bit : l.2 = true := (forced (fun _ => true) (pinnedModel _ (fun _ _ => rfl))).symm
    refine ⟨?_,bit⟩
    by_contra missed
    have oneLow : pinnedBoard.eval (· != l.1) = true := by
      apply pinnedModel
      intro h active
      exact bne_iff_ne.mpr (fun eq => missed (eq ▸ active))
    have impossible := forced _ oneLow
    simp [bit] at impossible
  · rintro ⟨hub,bit⟩
    have listed : [l] ∈ units (hubs.map fun h => (h,true)) := by
      refine List.mem_map.mpr ⟨l,?_,rfl⟩
      exact List.mem_map.mpr ⟨l.1,hub,Prod.ext rfl bit.symm⟩
    refine ⟨CNF.mem_vars.mpr ⟨[l],List.mem_append_left _ listed,l.2,by simp⟩,?_⟩
    intro a ok
    exact (Cslib.Logic.PL.Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp ok _ (List.mem_append_left _ listed))
      |>.elim fun lit ⟨mem,truth⟩ => (List.mem_singleton.mp mem) ▸ truth

theorem without_no_units : learn withoutUnits.1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l used
  have all := (learn_exact without_width l).mp used |>.2
  have high := all (fun _ => true) (spokeModel _ (fun _ _ _ _ => .inl rfl))
  have low := all (· != l.1) (oneLow_spokes l.1)
  simp [←high] at low

theorem both_satisfiable : Sat withUnits ∧ Sat withoutUnits := by
  exact ⟨⟨fun _ => true,pinnedModel _ (fun _ _ => rfl),fun _ _ => .inl rfl⟩,
    ⟨fun _ => true,spokeModel _ (fun _ _ _ _ => .inl rfl),fun _ _ => .inl rfl⟩⟩

private theorem leaves_three (p : Ports.Ends) (x y z : Nat) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ v, (v = x ∨ v = y ∨ v = z) ∧ v ≠ p.1 ∧ v ≠ p.2 := by
  by_cases free : x ≠ p.1 ∧ x ≠ p.2
  · exact ⟨x,.inl rfl,free⟩
  by_cases free' : y ≠ p.1 ∧ y ≠ p.2
  · exact ⟨y,.inr (.inl rfl),free'⟩
  exact ⟨z,.inr (.inr rfl),by omega⟩

private theorem all_live_in_scope {board : CNF Nat} (spokesThere : spokes ⊆ board)
    {p : Ports.Ends} {inside : List Nat} (part : inside ∈ Ports.parts (MixedRegion.geometry (board,rows)) p)
    (hasRow : Ports.body rows inside ≠ []) :
    ∀ v ∈ Pivot.names rows,v ≠ p.1 → v ≠ p.2 → v ∈ inside := by
  obtain ⟨h,owner,hp₁,hp₂⟩ := leaves_three p 6 7 8 (by decide) (by decide) (by decide)
  have hub : h ∈ hubs := by simpa only [hubs,List.mem_cons,List.not_mem_nil,or_false] using owner
  have off (v : Nat) (l : v ≠ p.1) (r : v ≠ p.2) : v ∉ MixedRegion.ports p :=
    fun hit => ((MixedRegion.ports_exact ..).mp hit).elim l r
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ hasRow
  obtain ⟨raw,localR⟩ := List.mem_filter.mp used
  obtain ⟨x,hx,insideX⟩ := (Ports.touches_exact ..).mp localR
  have actualX : x ∈ Pivot.names rows := List.mem_flatMap.mpr ⟨r,raw,hx⟩
  have first : [(x,true),(h,true)] ∈ MixedRegion.localBoard (board,rows) inside :=
    List.mem_filter.mpr ⟨spokesThere (edge_mem actualX hub),
      (MixedRegion.sees_exact ..).mpr ⟨(x,true),by simp,insideX⟩⟩
  have insideH := (MixedRegion.board_closed part first (l := (h,true)) (by simp)).resolve_right (off h hp₁ hp₂)
  intro v named left right
  have second : [(v,true),(h,true)] ∈ MixedRegion.localBoard (board,rows) inside :=
    List.mem_filter.mpr ⟨spokesThere (edge_mem named hub),
      (MixedRegion.sees_exact ..).mpr ⟨(h,true),by simp,insideH⟩⟩
  exact (MixedRegion.board_closed part second (l := (v,true)) (by simp)).resolve_right (off v left right)

theorem joined_refuses (board : CNF Nat) (spokesThere : spokes ⊆ board) :
    MixedRegion.pick 1 (board,rows) = none := by
  cases h : MixedRegion.pick 1 (board,rows) with
  | none => rfl
  | some pick =>
    obtain ⟨p,names⟩ := pick
    obtain ⟨part,live,cap⟩ := MixedRegion.pick_spec h
    have all := all_live_in_scope spokesThere part live
    obtain ⟨x,hx,xa,xb⟩ := leaves_three p 0 1 2 (by decide) (by decide) (by decide)
    obtain ⟨y,hy,ya,yb⟩ := leaves_three p 3 4 5 (by decide) (by decide) (by decide)
    have xUsed : x ∈ Pivot.names rows := by
      rcases hx with rfl | rfl | rfl <;> decide
    have yUsed : y ∈ Pivot.names rows := by
      rcases hy with rfl | rfl | rfl <;> decide
    have distinct : x ≠ y := by omega
    let keys := (MixedRegion.packet (board,rows) p names).2.2
    have contains (v : Nat) (used : v ∈ Pivot.names rows) (inside : v ∈ names) :
        v ∈ keys := by
      obtain ⟨t,old,appears⟩ := List.mem_flatMap.mp used
      have localT : t ∈ Ports.body rows names :=
        List.mem_filter.mpr ⟨old,(Ports.touches_exact ..).mpr ⟨v,appears,inside⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_dedup.mpr
        (List.mem_flatMap.mpr ⟨t,localT,appears⟩),List.contains_iff_mem.mpr inside⟩
    have range : ([x,y] : List Nat) ⊆ keys := by
      intro v inPair
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inPair
      rcases inPair with first | second
      · rw [first]
        exact contains x xUsed (all x xUsed xa xb)
      · rw [second]
        exact contains y yUsed (all y yUsed ya yb)
    have both : ([x,y] : List Nat).Nodup := by simp [distinct]
    have length := both.length_le_of_subset range
    change 2 ≤ keys.length at length
    change keys.length ≤ 1 at cap
    omega

theorem with_refuses : MixedRegion.pick 1 withUnits = none :=
  joined_refuses pinnedBoard (fun _ c => List.mem_append_right _ c)

theorem without_refuses : MixedRegion.pick 1 withoutUnits = none :=
  joined_refuses spokes (fun _ c => c)


private theorem noRawFact (r : Triple) (used : r ∈ rows) :
    touched (learn withUnits.1) r = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  obtain ⟨x,hx,knowledge⟩ := List.any_eq_true.mp checked
  have raw : x ∈ Pivot.names rows := List.mem_flatMap.mpr ⟨r,used,hx⟩
  have known : (x,true) ∈ learn withUnits.1 ∨ (x,false) ∈ learn withUnits.1 := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using knowledge
  exact noHubRaw raw (known.elim (fun h => (pinned_units_exact _).mp h |>.1)
    (fun h => (pinned_units_exact _).mp h |>.1))

theorem with_grounded_shape : normalize withUnits = (units (learn withUnits.1),rows) := by
  let facts := learn withUnits.1
  have already : ∀ c ∈ pinnedBoard,c.any facts.contains = true := by
    intro c used
    apply List.any_eq_true.mpr
    rcases List.mem_append.mp used with unit | edge
    · obtain ⟨l,lIn,rfl⟩ := List.mem_map.mp unit
      obtain ⟨h,owner,rfl⟩ := List.mem_map.mp lIn
      exact ⟨(h,true),by simp,List.contains_iff_mem.mpr ((pinned_units_exact _).mpr ⟨owner,rfl⟩)⟩
    · obtain ⟨x,_,someHub⟩ := List.mem_flatMap.mp edge
      obtain ⟨h,owner,rfl⟩ := List.mem_map.mp someHub
      exact ⟨(h,true),by simp,List.contains_iff_mem.mpr ((pinned_units_exact _).mpr ⟨owner,rfl⟩)⟩
  have near : pinnedBoard.flatMap (reduceClause facts) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c appears
    obtain ⟨old,used,present⟩ := List.mem_flatMap.mp appears
    simp [reduceClause,already old used] at present
  have noneRaw : rows.flatMap (harvest facts) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c appears
    obtain ⟨r,used,present⟩ := List.mem_flatMap.mp appears
    have untouched : touched facts r = false := noRawFact r used
    simp [harvest,untouched] at present
  have sameRaw : (rows.filter fun r => !touched facts r) = rows :=
    List.filter_eq_self.mpr (fun r used => by
      have untouched : touched facts r = false := noRawFact r used
      rw [untouched]; rfl)
  unfold normalize rewrite
  change (units facts ++ pinnedBoard.flatMap (reduceClause facts) ++ rows.flatMap (harvest facts),
    rows.filter fun r => !touched facts r) = _
  rw [near,noneRaw,sameRaw,List.append_nil,List.append_nil]

theorem without_grounded_shape : normalize withoutUnits = withoutUnits := by
  rw [normalize,without_no_units]
  have clause (c : Facts) : reduceClause [] c = [c] := by simp [reduceClause]
  have row (r : Triple) : touched [] r = false := by simp [touched]
  have board (f : CNF Nat) : f.flatMap (reduceClause []) = f := by
    induction f with
    | nil => rfl
    | cons c tail ih => simp [clause,ih]
  have added (f : Form) : f.flatMap (harvest []) = [] := by
    induction f with
    | nil => rfl
    | cons r tail ih => simp [harvest,row,ih]
  have sameRaw (f : Form) : (f.filter fun t => !touched [] t) = f :=
    List.filter_eq_self.mpr fun r _ => by simp [row]
  change (units [] ++ spokes.flatMap (reduceClause []) ++ rows.flatMap (harvest []),
    rows.filter fun t => !touched [] t) = (spokes,rows)
  rw [board,added,sameRaw]
  simp only [units,List.map_nil,List.nil_append,List.append_nil]

theorem without_still_refuses : MixedRegion.pick 1 (normalize withoutUnits) = none := by
  rw [without_grounded_shape,without_refuses]

private theorem unitBoard_avoids_raw {x : Nat} (used : x ∈ (units (learn withUnits.1)).vars) :
    x ∉ Pivot.names rows := by
  obtain ⟨c,listed,b,part⟩ := CNF.mem_vars.mp used
  obtain ⟨l,known,rfl⟩ := List.mem_map.mp listed
  obtain rfl := List.mem_singleton.mp part
  exact fun hit => noHubRaw hit ((pinned_units_exact _).mp known).1

private theorem two_independent (frame : CNF Nat)
    (off : ∀ v ∈ frame.vars,v ∉ Pivot.names rows) :
    (RegionPeel.core 1 (frame,rows)).2 = [] := by
  let s : State := (frame,rows)
  have onKey (x : Nat) (raw : x ∈ Pivot.names rows) : x ∈ Projected.keys s :=
    List.mem_dedup.mpr (List.mem_append_right _ raw)
  have board_ne₀ : ∀ v ∈ s.1.vars,v ∉ ([0] : List Nat) := by
    intro v used inside
    have eq := List.mem_singleton.mp inside
    subst v
    exact off _ used (by decide)
  have board_ne₃ : ∀ v ∈ s.1.vars,v ∉ ([3] : List Nat) := by
    intro v used inside
    have eq := List.mem_singleton.mp inside
    subst v
    exact off _ used (by decide)
  have model₀ : Pinned (Ports.body rows [0],(1,2)) := by
    refine ⟨fun v => Decidable.decide (v ≤ 1),?_,rfl,rfl⟩
    intro r listed
    change r ∈ [(0,1,2)] at listed
    obtain rfl := List.mem_singleton.mp listed
    exact .inl rfl
  have model₃ : Pinned (Ports.body rows [3],(4,5)) := by
    refine ⟨fun v => Decidable.decide (v ≤ 4),?_,rfl,rfl⟩
    intro r listed
    change r ∈ [(3,4,5)] at listed
    obtain rfl := List.mem_singleton.mp listed
    exact .inl rfl
  have rawClosed₀ : Ports.Closed rows (1,2) [0] := by
    unfold Ports.Closed
    decide
  have rawClosed₃ : Ports.Closed rows (4,5) [3] := by
    unfold Ports.Closed
    decide
  have no₀ : Ports.body (RegionPeel.core 1 s).2 [0] = [] := by
    exact RegionPeel.core_clears_region (s := s) (limit := 1) (p := (1,2)) (owned := [0])
      (RegionPeel.portPairs_exact.mpr ⟨onKey 1 (by decide),onKey 2 (by decide)⟩)
      (by decide) (by decide) board_ne₀ rawClosed₀ (by decide) (.inr model₀)
  have no₃ : Ports.body (RegionPeel.core 1 s).2 [3] = [] := by
    exact RegionPeel.core_clears_region (s := s) (limit := 1) (p := (4,5)) (owned := [3])
      (RegionPeel.portPairs_exact.mpr ⟨onKey 4 (by decide),onKey 5 (by decide)⟩)
      (by decide) (by decide) board_ne₃ rawClosed₃ (by decide) (.inr model₃)
  change (RegionPeel.core 1 s).2 = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have was := (RegionPeel.core_rows 1 s).subset used
  change r ∈ [(0,1,2),(3,4,5)] at was
  simp only [List.mem_cons,List.not_mem_nil,or_false] at was
  rcases was with rfl | rfl
  · have remains : ((0,1,2) : Triple) ∈ Ports.body (RegionPeel.core 1 s).2 [0] :=
      List.mem_filter.mpr ⟨used,by decide⟩
    rw [no₀] at remains
    exact List.not_mem_nil remains
  · have remains : ((3,4,5) : Triple) ∈ Ports.body (RegionPeel.core 1 s).2 [3] :=
      List.mem_filter.mpr ⟨used,by decide⟩
    rw [no₃] at remains
    exact List.not_mem_nil remains

theorem with_removes_all : (RegionPeel.core 1 (normalize withUnits)).2 = [] := by
  rw [with_grounded_shape]
  exact two_independent (units (learn withUnits.1)) (fun x hx => unitBoard_avoids_raw hx)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround.Hubs
