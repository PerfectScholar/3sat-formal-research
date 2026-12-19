import ResidualLinearPacketSyndromeChordBound
import ResidualLinearPacketSyndromeClosureNative
import ReplayLinearPacketSyndrome1645

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Replay

open ForestSelect.Replay (densePositive denseNegative)

set_option maxHeartbeats 3800000
set_option maxRecDepth 16800

def origin (i : Nat) : Nat := 10*i+10

def chord (i : Nat) : Edge := (origin i,origin i+1)

def gadget (i : Nat) : Menus :=
  let a := origin i
  [((chord i,false),((a+3,a+4),false)),
   (((a,a+2),false),((a+5,a+6),false)),
   (((a+1,a+2),false),((a+7,a+8),false))]

def padding (n : Nat) : Menus := (List.range n).flatMap gadget

def extend (core : Menus) (n : Nat) : Menus := core ++ padding n

private theorem extend_edges (core : Menus) (n : Nat) :
    allEdges (extend core n) = allEdges core ++ (List.range n).flatMap (allEdges ∘ gadget) := by
  simp only [extend,allEdges,List.flatMap_append,padding,List.flatMap_assoc,Function.comp_def]

private theorem gadget_interval {i : Nat} {e : Edge} (he : e ∈ allEdges (gadget i)) :
    origin i ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < origin i+10 := by
  simp [gadget,allEdges,chord] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem gadget_distinct (i : Nat) : (allEdges (gadget i)).Nodup := by
  simp [gadget,allEdges,chord,Nat.add_eq_left]

private theorem padding_distinct (n : Nat) :
    ((List.range n).flatMap (allEdges ∘ gadget)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => gadget_distinct i,?_⟩
  apply List.pairwise_lt_range.imp
  intro i j order e hi hj
  have h := gadget_interval hi
  have k := gadget_interval hj
  unfold origin at h k
  omega

theorem extend_distinct {core : Menus} (nd : (allEdges core).Nodup)
    (small : ∀ e ∈ allEdges core,e.1 < 10) (n : Nat) : (allEdges (extend core n)).Nodup := by
  rw [extend_edges]
  refine List.nodup_append.mpr ⟨nd,padding_distinct n,?_⟩
  intro e before d after eq
  subst d
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp after
  have ib := gadget_interval used
  have sm := small e before
  unfold origin at ib
  omega

private theorem omitted_of_later_link {xs : List Edge} {e : Edge} {later : List Edge}
    (nd : (xs ++ e :: later).Nodup) (linked : Linked (greedyTree later) e.1 e.2) :
    e ∉ greedyTree (xs ++ e :: later) := by
  have tail := (List.nodup_append.mp nd).2.1
  have no : ¬ forestCheck (e :: greedyTree later) = true := by
    intro h
    have ok : (e :: greedyTree later).Nodup :=
      List.nodup_cons.mpr ⟨fun he => (List.nodup_cons.mp tail).1 ((greedyTree_spans
        (List.nodup_cons.mp tail).2).subset.subset he),forest_nodup (greedyTree_spans
        (List.nodup_cons.mp tail).2).forest⟩
    exact ((forestCheck_exact ok).mp h).1 linked
  have skip : keepEdge (greedyTree later) e = greedyTree later := by simp [keepEdge,no]
  have skipped : greedyTree (xs ++ e :: later) = greedyTree (xs ++ later) := by
    simp only [greedyTree,List.foldr_append,List.foldr_cons]
    exact congrArg (fun tree => xs.foldr (fun d acc => keepEdge acc d) tree) skip
  have subset := (show (xs ++ later).Sublist (xs ++ e :: later) from
    (List.Sublist.refl xs).append ((List.Sublist.refl later).cons e))
  rw [skipped]
  intro he
  have hit := (greedyTree_spans (nd.sublist subset)).subset.subset he
  rcases List.mem_append.mp hit with before | after
  · exact (List.nodup_append.mp nd).2.2 e before e List.mem_cons_self rfl
  · exact (List.nodup_cons.mp tail).1 after

private theorem marked_chord {core : Menus} {n i : Nat} (inside : i < n)
    (nd : (allEdges (extend core n)).Nodup) :
    chord i ∈ Fundamental.chords (allEdges (extend core n)) (greedyTree (allEdges (extend core n))) := by
  let a := origin i
  obtain ⟨prior,tail,split⟩ := List.append_of_mem (List.mem_range.mpr inside)
  have eq : allEdges (extend core n) =
      (allEdges core ++ prior.flatMap (allEdges ∘ gadget)) ++ chord i ::
        ([(a+3,a+4),(a,a+2),(a+5,a+6),(a+1,a+2),(a+7,a+8)] ++
          tail.flatMap (allEdges ∘ gadget)) := by
    rw [extend_edges,split]
    simp [gadget,allEdges,a,List.flatMap_append,List.append_assoc]
  rw [eq] at nd ⊢
  have tailNd := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  have basis := greedyTree_spans tailNd
  have path : Linked (greedyTree ([(a+3,a+4),(a,a+2),(a+5,a+6),(a+1,a+2),(a+7,a+8)] ++
          tail.flatMap (allEdges ∘ gadget))) a (a+1) :=
    Relation.EqvGen.trans a (a+2) (a+1) (basis.path (a,a+2) (by simp))
      (Relation.EqvGen.symm (a+1) (a+2) (basis.path (a+1,a+2) (by simp)))
  exact List.mem_filter.mpr ⟨by simp,by simpa using omitted_of_later_link nd path⟩

def marks (n : Nat) : Finset Edge := ((List.range n).map chord).toFinset

theorem mark_count (n : Nat) : (marks n).card = n := by
  have inj : Function.Injective chord := by
    intro i j eq
    have h := congrArg Prod.fst eq
    change origin i = origin j at h
    unfold origin at h
    omega
  simp [marks,List.toFinset_card_of_nodup ((List.nodup_range).map inj)]

private theorem one_mark {core : Menus} (small : ∀ e ∈ allEdges core,e.1 < 10)
    (n : Nat) : ∀ m ∈ extend core n, ¬ (m.1.1 ∈ marks n ∧ m.2.1 ∈ marks n) := by
  intro m used both
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_toFinset.mp both.2)
  rcases List.mem_append.mp used with early | late
  · have ht := small m.2.1 (List.mem_flatMap.mpr ⟨m,early,by simp⟩)
    rw [← hj] at ht
    change origin j < 10 at ht
    unfold origin at ht
    omega
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp late
    have h := congrArg Prod.fst hj
    simp [gadget] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp only [chord] at h <;> unfold origin at h <;> omega

theorem extended_frontier_exponential {core : Menus} (nd : (allEdges core).Nodup)
    (small : ∀ e ∈ allEdges core,e.1 < 10) (n : Nat) :
    2^n ≤ (frontier (Batch.fullBoard (extend core n)) (extend core n)).length := by
  have allNd := extend_distinct nd small n
  have listed (e : Edge) (he : e ∈ marks n) :
      e ∈ Fundamental.chords (allEdges (extend core n)) (greedyTree (allEdges (extend core n))) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact marked_chord (List.mem_range.mp hi) allNd
  simpa only [mark_count] using frontier_chord_lower_bound allNd (marks n) listed (one_mark small n)

theorem negative_extended_frontier_exponential (n : Nat) :
    2^n ≤ (frontier (Batch.fullBoard (extend denseNegative n)) (extend denseNegative n)).length := by
  apply extended_frontier_exponential
  · decide +kernel
  · intro e he
    simp [denseNegative,allEdges] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem negative_extended_simple (n : Nat) :
    PairBatch.Simple.simpleCheck (allEdges (extend denseNegative n)) = true := by
  have small (e : Edge) (he : e ∈ allEdges denseNegative) : e.1 < 10 := by
    simp [denseNegative,allEdges] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have nd := extend_distinct (core := denseNegative) (by decide +kernel) small n
  have ordered (e : Edge) (he : e ∈ allEdges (extend denseNegative n)) : e.1 < e.2 := by
    rw [extend_edges] at he
    rcases List.mem_append.mp he with hc | hp
    · simp [denseNegative,allEdges] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
      exact (gadget_interval hi).2.1
  apply (PairBatch.Simple.simple_exact _).mpr
  have normal : (allEdges (extend denseNegative n)).map PairBatch.Simple.normalEdge =
      allEdges (extend denseNegative n) := by
    conv_rhs => rw [← List.map_id (allEdges (extend denseNegative n))]
    apply List.map_congr_left
    intro e he
    simp [PairBatch.Simple.normalEdge,ordered e he]
  exact ⟨fun e he => Nat.ne_of_lt (ordered e he),normal.symm ▸ nd⟩

theorem negative_extended_length (n : Nat) : (extend denseNegative n).length = 5 + 3*n := by
  have len (is : List Nat) : (is.flatMap gadget).length = 3*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [gadget,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [extend,padding,len,show denseNegative.length = 5 by rfl]

theorem positive_extended_frontier_exponential (n : Nat) :
    2^n ≤ (frontier (Batch.fullBoard (extend densePositive n)) (extend densePositive n)).length := by
  apply extended_frontier_exponential
  · rw [ForestSelect.Replay.dense_same_edges]
    decide +kernel
  · rw [ForestSelect.Replay.dense_same_edges]
    intro e he
    simp [denseNegative,allEdges] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private def basePicks : Picks := (select denseNegative [false,true,false,false]).take 4

private def paddingPicks (n : Nat) : Picks :=
  ((padding n).zipIdx 5).map (rowPick fun _ => true)

private def partialPicks (n : Nat) : Picks := basePicks ++ paddingPicks n

private theorem padding_right_edges (n : Nat) :
    edges (paddingPicks n) = (padding n).map (fun m => m.2.1) := by
  calc
    _ = (((padding n).zipIdx 5).map Prod.fst).map (fun m => m.2.1) := by
      simp only [paddingPicks,edges,List.map_map]
      rfl
    _ = _ := by rw [List.zipIdx_map_fst]

private theorem right_shape {n : Nat} {e : Edge} (he : e ∈ edges (paddingPicks n)) :
    10 ≤ e.1 ∧ e.2 = e.1+1 ∧ e.1 % 2 = 1 := by
  rw [padding_right_edges] at he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,_,seen⟩ := List.mem_flatMap.mp hm
  simp [gadget] at seen
  rcases seen with rfl | rfl | rfl <;> simp [origin] <;> omega

private theorem right_nd (n : Nat) : (edges (paddingPicks n)).Nodup := by
  have sub (ms : Menus) : (ms.map fun m => m.2.1).Sublist (allEdges ms) := by
    induction ms with
    | nil => exact List.Sublist.refl _
    | cons m ms ih => exact (ih.cons_cons m.2.1).cons m.1.1
  have nd : (allEdges (padding n)).Nodup := by
    simpa only [extend,List.nil_append,allEdges,List.flatMap_append,List.flatMap_nil] using
      (show (allEdges (extend [] n)).Nodup from extend_distinct (by simp [allEdges]) (by simp [allEdges]) n)
  rw [padding_right_edges]
  exact nd.sublist (sub _)

private theorem right_forest (n : Nat) : Forest (edges (paddingPicks n)) := by
  apply freeLabels_forest (right_nd n)
  intro label
  let v (i : Nat) := if i % 2 = 0 then label (i-1,i) else false
  refine ⟨v,?_⟩
  intro e he
  obtain ⟨_,succ,odd⟩ := right_shape he
  have even : e.2 % 2 = 0 := by omega
  have same : (e.2-1,e.2) = e := Prod.ext (by omega) rfl
  have notEven : e.1 % 2 ≠ 0 := by omega
  simp [edgeBit,v,notEven,even,same]

private theorem partial_forest (n : Nat) : Forest (edges (partialPicks n)) := by
  have small (e : Edge) (he : e ∈ edges basePicks) : e.1 < 10 ∧ e.2 < 10 := by
    change e ∈ [(0,1),(1,3),(0,4),(1,2)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have ndBase : (edges basePicks).Nodup := by decide +kernel
  have baseForest : Forest (edges basePicks) := (forestCheck_exact ndBase).mp (by decide +kernel)
  have split : edges (partialPicks n) = edges basePicks ++ edges (paddingPicks n) := List.map_append ..
  have nd : (edges (partialPicks n)).Nodup := by
    rw [split]
    refine List.nodup_append.mpr ⟨ndBase,right_nd n,?_⟩
    intro e he d hd eq
    subst d
    have low := (small e he).1
    have high := (right_shape hd).1
    omega
  apply freeLabels_forest nd
  intro labels
  obtain ⟨p,hp⟩ := forest_realizes baseForest labels
  obtain ⟨q,hq⟩ := forest_realizes (right_forest n) labels
  refine ⟨fun v => if v < 10 then p v else q v,?_⟩
  intro e used
  rw [split] at used
  rcases List.mem_append.mp used with base | pad
  · obtain ⟨lo,hi⟩ := small e base
    simpa only [edgeBit,ite_eq_left lo,ite_eq_left hi] using hp e base
  · obtain ⟨lo,succ,_⟩ := right_shape pad
    have lo' : ¬ e.1 < 10 := by omega
    have hi' : ¬ e.2 < 10 := by omega
    simpa only [edgeBit,ite_eq_right lo',ite_eq_right hi'] using hq e pad

private theorem partial_available (n : Nat) :
    partialPicks n ⊆ Batch.catalogue (extend denseNegative n) := by
  have catalog :
      Batch.catalogue (extend denseNegative n) = Batch.catalogue denseNegative ++
        ((padding n).zipIdx 5).flatMap (fun w => [rowPick (fun _ => false) w,rowPick (fun _ => true) w]) := by
    unfold Batch.catalogue extend
    rw [List.zipIdx_append,List.flatMap_append]
    rfl
  intro p hp
  rw [catalog]
  rcases List.mem_append.mp hp with base | pad
  · exact List.mem_append_left _ (Batch.selected_in_catalogue _ _ ((List.take_sublist _ _).subset base))
  · obtain ⟨entry,inPad,rfl⟩ := List.mem_map.mp pad
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry,inPad,by simp⟩)

private theorem partial_indices (n : Nat) : ((partialPicks n).map ForestSelect.menuId).Nodup := by
  have base : basePicks.map ForestSelect.menuId = [0,1,2,3] := rfl
  have pad : (paddingPicks n).map ForestSelect.menuId = List.range' 5 (padding n).length := by
    simp [paddingPicks,List.map_map,Function.comp_def,ForestSelect.menuId,rowPick,List.zipIdx_map_snd]
  rw [partialPicks,List.map_append,base,pad]
  refine List.nodup_append.mpr ⟨by decide,List.nodup_range',?_⟩
  intro a ha b hb eq
  subst b
  obtain ⟨i,_,eq⟩ := List.mem_range'.mp hb
  simp at ha
  omega

theorem negative_extended_unsat (n : Nat) :
    ¬ ∃ bits p, Fits (select (extend denseNegative n) bits) p := by
  rintro ⟨bits,p,fit⟩
  have whole := (PairBatch.SignSplit.Graph.menuModel_exact _ _).mpr ⟨bits,fit⟩
  have core : PairBatch.SignSplit.Graph.MenuModel denseNegative p :=
    fun m hm => whole m (List.mem_append_left _ hm)
  obtain ⟨bs,hs⟩ := (PairBatch.SignSplit.Graph.menuModel_exact _ _).mp core
  exact ForestSelect.Replay.dense_negative_unsatisfiable ⟨bs,p,hs⟩

theorem negative_extended_shortfall_one (n : Nat) :
    (extend denseNegative n).length - (ForestSelect.best (extend denseNegative n)).1.card = 1 := by
  classical
  let ms := extend denseNegative n
  let chosen := partialPicks n
  let set := chosen.toFinset
  have ids : (chosen.map ForestSelect.menuId).Nodup := partial_indices n
  have nd := List.Nodup.of_map ForestSelect.menuId ids
  have forest := partial_forest n
  have forestNd := forest_nodup forest
  have eq : ForestSelect.optionEdge '' (set : Set Pick) = ((edges chosen).toFinset : Set Edge) := by
    ext e
    simp [set,edges,ForestSelect.optionEdge,List.mem_map]
  have graphicInd : ForestSelect.graphic.Indep (set : Set Pick) := by
    rw [ForestSelect.graphic,Matroid.comap_indep_iff,eq]
    refine ⟨(forestMatroid_list forestNd).mpr forest,?_⟩
    intro p hp q hq same
    exact (List.nodup_map_iff_inj_on nd).mp forestNd _ (List.mem_toFinset.mp hp)
      _ (List.mem_toFinset.mp hq) same
  have partInd : ForestSelect.partition.Indep (set : Set Pick) := by
    apply Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff.mpr
    intro p hp q hq same
    exact (List.nodup_map_iff_inj_on nd).mp ids _ (List.mem_toFinset.mp hp) _ (List.mem_toFinset.mp hq) same
  have inside : set ⊆ ForestSelect.pool ms := fun _ hh =>
    List.mem_toFinset.mpr (partial_available n (List.mem_toFinset.mp hh))
  have lower := (ForestSelect.best_spec ms).1.2.2 set inside ⟨graphicInd,partInd⟩
  have size : set.card = 4 + (padding n).length := by
    change chosen.toFinset.card = _
    rw [List.toFinset_card_of_nodup nd]
    simp [chosen,partialPicks,paddingPicks,show basePicks.length = 4 by rfl]
  have total : ms.length = 5 + (padding n).length := List.length_append ..
  have notFull : (ForestSelect.best ms).1.card ≠ ms.length := by
    intro h
    exact negative_extended_unsat _ (ForestSelect.forestSelection_satisfies ((ForestSelect.best_full_iff ms).mp h))
  have upper := ForestSelect.best_card_le ms
  change ms.length - (ForestSelect.best ms).1.card = 1
  omega

theorem raw_attempt_refuses_below_power (n cap : Nat) (budget : cap < 2^n) :
    Syndrome.attempt cap (extend denseNegative n) = none := by
  let ms := extend denseNegative n
  let rows := Batch.fullBoard ms
  unfold Syndrome.attempt
  change ((limited rows cap ms).map (fun ws => ws.contains (target rows ms))) = none
  cases got : limited rows cap ms with
  | none => rfl
  | some table =>
    obtain ⟨within,rfl⟩ := (limited_spec rows cap ms table).mp got
    have finalSize (todo : Menus) (ok : WithinCap rows cap todo) :
        (encStates (frontier rows todo)).length ≤ cap := by
      cases todo with
      | nil => exact ok
      | cons _ _ => exact ok.2
    have storage : (frontier rows ms).length ≤ (encStates (frontier rows ms)).length :=
      Turing.MultiTapeTM.SizedListEncoding.length_le (encA := encWord) (encL := encStates) _
    exact (Nat.not_le_of_gt budget ((negative_extended_frontier_exponential n).trans
      (storage.trans (finalSize ms within)))).elim

private def observations (n : Nat) :=
  let sat := extend densePositive n
  let unsat := extend denseNegative n
  (sat.length,(closed sat).2.length,(frontier (Batch.fullBoard sat) sat).length,
    Closure.attempt sat,Closure.attempt unsat)

#eval (observations 0,observations 1,observations 2)

theorem padding_absorbed_on_replay :
    (closed (extend densePositive 1)).2.length = 10 ∧
      (closed (extend densePositive 2)).2.length = 10 := by
  decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Replay

