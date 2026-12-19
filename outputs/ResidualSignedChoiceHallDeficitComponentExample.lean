import ResidualSignedChoiceHallDeficitComponentNative

/-! Both branches of the comparison have the same unbounded global deficit. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents

open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components merge touches resources components_perm)
open PairSaturation (oneDeficitAccepts oneDeficitRejects)

private def seed (yes : Bool) : SignQuery := if yes then oneDeficitAccepts else oneDeficitRejects

private def extra (n : Nat) : List Nat := (List.range n).map (3 + ·)

def family (yes : Bool) (n : Nat) : SignQuery :=
  let core := seed yes
  (core.1 ++ extra n,core.2.1 ++ extra n,core.2.2 ++ (extra n).map fun k => ([k],[k]))

private def unitBlock (j : Nat) : Family := [tag (([3+j],[3+j]),2+j)]

private def baseBlock (yes : Bool) : Family := (cells (seed yes)).reverse

private theorem extra_scope {n k : Nat} : k ∈ extra n ↔ 3 ≤ k ∧ k < 3+n := by
  constructor
  · intro found
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp found
    have before := List.mem_range.mp hj
    omega
  · rintro ⟨first,top⟩
    exact List.mem_map.mpr ⟨k-3,List.mem_range.mpr (by omega),by omega⟩

private theorem cells_succ (yes : Bool) (n : Nat) :
    cells (family yes (n+1)) = cells (family yes n) ++ unitBlock n := by
  have size : (family yes n).2.2.length = 2+n := by
    cases yes <;> simp [family,seed,extra,oneDeficitAccepts,oneDeficitRejects] <;> omega
  have rows : (family yes (n+1)).2.2 = (family yes n).2.2 ++ [([3+n],[3+n])] := by
    simp [family,extra,List.range_succ,List.append_assoc]
  simp [cells,rows,List.zipIdx_append,size,unitBlock]

private theorem cell_scope {yes : Bool} {n : Nat} {c : Cell} (inCells : c ∈ cells (family yes n)) :
    ∀ x ∈ c.2.flatten, ∃ k < 3+n, x = Sum.inl k := by
  induction n with
  | zero =>
    cases yes <;> simp [cells,family,extra,seed,oneDeficitAccepts,oneDeficitRejects] at inCells
    all_goals rcases inCells with rfl | rfl <;> simp [tag]
  | succ n ih =>
    rw [cells_succ] at inCells
    rcases List.mem_append.mp inCells with earlier | current
    · intro x hx
      obtain ⟨k,allowed,eq⟩ := ih earlier x hx
      exact ⟨k,by omega,eq⟩
    · have eq := List.mem_singleton.mp current
      subst c
      intro x used
      have isNew : x = Sum.inl (3+n) := by simpa [unitBlock,tag] using used
      exact ⟨3+n,by omega,isNew⟩

private theorem extra_isolated {yes : Bool} {n : Nat} {b : Family}
    (inSplit : b ∈ split (family yes n)) : touches (unitBlock n).head! b = false := by
  apply Bool.eq_false_iff.mpr
  intro collision
  obtain ⟨c,added,old⟩ := List.any_eq_true.mp collision
  have current : c = Sum.inl (3+n) := by simpa [unitBlock,tag] using added
  obtain ⟨origin,there,used⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp old)
  have oldCell : origin ∈ cells (family yes n) := (components_perm _).mem_iff.mp
    (List.mem_flatten.mpr ⟨b,inSplit,there⟩)
  obtain ⟨k,earlier,same⟩ := cell_scope oldCell c used
  have eq : k = 3+n := Sum.inl.inj (same.symm.trans current)
  omega

theorem family_split (yes : Bool) (n : Nat) :
    split (family yes n) = (List.range n).reverse.map unitBlock ++ [baseBlock yes] := by
  induction n with
  | zero => cases yes <;> rfl
  | succ n ih =>
    have append : split (family yes (n+1)) = merge (split (family yes n)) (unitBlock n).head! := by
      simp [split,components,cells_succ,unitBlock,List.foldl_append]
    have noMerge : ((split (family yes n)).filter (touches (unitBlock n).head!)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      exact fun b hb => Bool.eq_false_iff.mp (extra_isolated hb)
    have allKeep : ((split (family yes n)).filter (fun b => !touches (unitBlock n).head! b)) = split (family yes n) := by
      apply List.filter_eq_self.mpr
      intro b used
      simp [extra_isolated used]
    rw [append,merge,noMerge,allKeep,ih,List.range_succ,List.reverse_append]
    simp [unitBlock]

theorem family_deficit (yes : Bool) (n : Nat) :
    2 * (family yes n).2.2.length - (family yes n).2.1.toFinset.card = n+1 := by
  have nd : (extra n).Nodup := List.nodup_range.map (by intro i j eq; change 3+i = 3+j at eq; omega)
  have core : (seed yes).2.1 = [0,1,2] := by cases yes <;> rfl
  have distinct : ((family yes n).2.1).Nodup := by
    simp only [family,core,List.nodup_append']
    refine ⟨by decide,nd,List.disjoint_left.mpr (fun k inside outside => ?_)⟩
    have low : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using inside
    have high := (extra_scope.mp outside).1
    omega
  rw [List.toFinset_card_of_nodup distinct]
  cases yes <;> simp [family,seed,extra,oneDeficitAccepts,oneDeficitRejects] <;> omega

theorem family_global_gates (yes : Bool) {n : Nat} (more : 0 < n) :
    PairSaturation.gate (family yes n) = false ∧ PairSaturation.oneGate (family yes n) = false := by
  have defect := family_deficit yes n
  refine ⟨Bool.eq_false_iff.mpr (fun ready => ?_),Bool.eq_false_iff.mpr (fun ready => ?_)⟩
  · have eq := ((PairSaturation.gate_exact _).mp ready).1
    simp only [Fintype.card_fin] at eq
    omega
  · have eq := ((PairSaturation.oneGate_exact _).mp ready).1
    omega

private theorem cover_family (yes : Bool) (n : Nat) : coverGate (family yes n) = true := by
  apply List.all_eq_true.mpr
  intro k needed
  change k ∈ (seed yes).2.1 ++ extra n at needed
  apply List.contains_iff_mem.mpr
  have bySplit (b : Family) (used : b ∈ split (family yes n)) (seen : Sum.inl k ∈ resources b) :
      Sum.inl k ∈ resources (cells (family yes n)) := by
    obtain ⟨c,inBlock,hc⟩ := List.mem_flatMap.mp seen
    exact List.mem_flatMap.mpr ⟨c,(components_perm _).mem_iff.mp (List.mem_flatten.mpr ⟨b,used,inBlock⟩),hc⟩
  rcases List.mem_append.mp needed with core | fresh
  · apply bySplit (baseBlock yes) (by simp [family_split])
    cases yes <;> simp [seed,oneDeficitAccepts,oneDeficitRejects] at core
    all_goals rcases core with rfl | rfl | rfl <;> decide
  · obtain ⟨j,lt,rfl⟩ := List.mem_map.mp fresh
    exact bySplit (unitBlock j) (by simp [family_split,List.mem_map_of_mem lt]) (by simp [unitBlock,tag,resources])

private theorem read_tag {q : SignQuery} {row : (List Nat × List Nat) × Nat} (used : row ∈ q.2.2.zipIdx) :
    readPair q (tag row) = row.1 := by
  simp [readPair,tag,List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp used]

private theorem seed_core (yes : Bool) : (seed yes).1 = [0,1,2] ∧ (seed yes).2.1 = [0,1,2] := by
  cases yes <;> exact ⟨rfl,rfl⟩

private theorem core_resources {yes : Bool} {k : Nat} (used : Sum.inl k ∈ resources (baseBlock yes)) : k < 3 := by
  obtain ⟨c,here,hit⟩ := List.mem_flatMap.mp used
  have seen : c ∈ cells (family yes 0) := by simpa [baseBlock,family,extra] using here
  obtain ⟨v,inRange,eq⟩ := cell_scope seen (Sum.inl k) hit
  exact Sum.inl.inj eq ▸ inRange

private theorem base_keep (yes : Bool) (n : Nat) : keep (baseBlock yes) ([0,1,2] ++ extra n) = [0,1,2] := by
  have first : keep (baseBlock yes) [0,1,2] = [0,1,2] := by cases yes <;> rfl
  have second : keep (baseBlock yes) (extra n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k later offered
    exact (Nat.not_lt_of_ge (extra_scope.mp later).1) (core_resources (List.contains_iff_mem.mp offered))
  unfold keep at first second ⊢
  rw [List.filter_append,first,second,List.append_nil]

private theorem core_subquery (yes : Bool) (n : Nat) :
    subQuery (family yes n) (baseBlock yes) = subQuery (seed yes) (baseBlock yes) := by
  have initial : keep (baseBlock yes) [0,1,2] = [0,1,2] := by cases yes <;> rfl
  have unchanged : (baseBlock yes).map (readPair (family yes n)) = (baseBlock yes).map (readPair (seed yes)) := by
    apply List.map_congr_left
    intro cell found
    have source : cell ∈ cells (seed yes) := by simpa [baseBlock] using found
    obtain ⟨item,seen,rfl⟩ := List.mem_map.mp source
    exact (read_tag (q := family yes n) (by
      simp only [family,List.zipIdx_append]
      exact List.mem_append_left _ seen)).trans (read_tag seen).symm
  simp only [subQuery,family,(seed_core yes).1,(seed_core yes).2,base_keep,initial]
  exact congrArg (fun rows => ([0,1,2],[0,1,2],rows)) unchanged

private theorem core_reply (yes : Bool) (n : Nat) : localSolve (subQuery (family yes n) (baseBlock yes)) = some yes := by
  rw [core_subquery]
  cases yes <;> decide +kernel

private theorem unit_query {yes : Bool} {n j : Nat} (within : j < n) :
    (subQuery (family yes n) (unitBlock j)).2.1.toFinset = {3+j} ∧
    (subQuery (family yes n) (unitBlock j)).2.2 = [([3+j],[3+j])] := by
  have key : ∀ {k : Nat}, Sum.inl k ∈ resources (unitBlock j) ↔ k = 3+j := by
    intro k
    simp [resources,unitBlock,tag]
  constructor
  · ext k
    simp only [subQuery,family,(seed_core yes).2,keep,List.mem_toFinset,List.mem_filter,List.contains_iff_mem,
      key,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨List.mem_append_right _ (extra_scope.mpr (by omega)),rfl⟩
  · have zipped : (([3+j],[3+j]),2+j) ∈ (family yes n).2.2.zipIdx := by
      have len : (seed yes).2.2.length = 2 := by cases yes <;> rfl
      have atIndex : (extra n)[j]? = some (3+j) := by
        simp [extra,List.getElem?_range within]
      apply List.mem_zipIdx_iff_getElem?.mpr
      simp only [family]
      rw [List.getElem?_append_right (by simp [len])]
      simp [List.getElem?_map,atIndex,len]
    simp only [subQuery,unitBlock,List.map_cons,List.map_nil,read_tag zipped]

private theorem unit_reply {yes : Bool} {n j : Nat} (within : j < n) :
    localSolve (subQuery (family yes n) (unitBlock j)) = some true := by
  let next := subQuery (family yes n) (unitBlock j)
  obtain ⟨demand,rows⟩ := unit_query (yes := yes) within
  change next.2.1.toFinset = {3+j} at demand
  change next.2.2 = [([3+j],[3+j])] at rows
  have options (i : Fin next.2.2.length) (b : Bool) : PairSaturation.options next i b = {3+j} := by
    have len : next.2.2.length = 1 := by simp [rows]
    have under := i.isLt.trans_le len.le
    have zero : i.val = 0 := by omega
    cases b <;> simp [PairSaturation.options,PairSaturation.menu,rows,zero]
  have exactOne : PairSaturation.oneGate next = true := (PairSaturation.oneGate_exact _).mpr
    ⟨by simp [demand,rows],fun i b => by simp [options]⟩
  have notFull : PairSaturation.gate next ≠ true := by
    intro full
    have impossible := ((PairSaturation.gate_exact _).mp full).1
    rw [Fintype.card_fin,demand,rows] at impossible
    simp at impossible
  rw [localSolve,ite_eq_right notFull,(PairSaturation.decideOne_exact exactOne)]
  refine ⟨fun _ => false,fun _ => 3+j,?_,fun i => by simp [options],fun k used => ?_⟩
  · have card : next.2.2.length = 1 := by simp [rows]
    intro i j _
    exact (finCongr card).injective (Subsingleton.elim _ _)
  · have bound : 0 < next.2.2.length := by simp [rows]
    exact ⟨⟨0,bound⟩,by simpa [options,demand] using used⟩

theorem family_run (yes : Bool) (n : Nat) : run (family yes n) = some yes := by
  rw [run,ite_eq_left (cover_family yes n)]
  let outputs := (split (family yes n)).map (fun block => localSolve (subQuery (family yes n) block))
  change settle outputs = some yes
  cases yes
  · have reject : outputs.contains (some false) = true := List.contains_iff_mem.mpr (List.mem_map.mpr
      ⟨baseBlock false,by simp [family_split],core_reply false n⟩)
    rw [settle,ite_eq_left reject]
  · have accept : outputs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro answer seen
      obtain ⟨block,inSplit,rfl⟩ := List.mem_map.mp seen
      rw [family_split] at inSplit
      apply beq_iff_eq.mpr
      rcases List.mem_append.mp inSplit with one | base
      · obtain ⟨j,used,rfl⟩ := List.mem_map.mp one
        exact unit_reply (List.mem_range.mp (List.mem_reverse.mp used))
      · rw [List.mem_singleton.mp base]
        exact core_reply true n
    have noReject : outputs.contains (some false) ≠ true := by
      intro no
      have eq := List.all_eq_true.mp accept _ (List.contains_iff_mem.mp no)
      have impossible : (some false : Option Bool) = some true := beq_iff_eq.mp eq
      exact Bool.noConfusion (Option.some.inj impossible)
    rw [settle,ite_eq_right noReject,ite_eq_left accept]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents
