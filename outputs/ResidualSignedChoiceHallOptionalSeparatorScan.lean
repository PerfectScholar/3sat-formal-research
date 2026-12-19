import ResidualSignedChoiceHallOptionalSeparator
import ResidualSignedChoiceHallDeficitComponentNative

/-! Erase a shared optional slot once, then resolve its possible allocations. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator

open Cslib.Logic.PL
open PairSaturation (menu options)

abbrev Menus := List Nat × List Nat

def wipe (slot : Nat) (xs : List Nat) : List Nat := xs.filter (· != slot)

def wipeMenus (slot : Nat) (row : Menus) : Menus := (wipe slot row.1,wipe slot row.2)

def clear (q : SignQuery) (slot : Nat) : SignQuery :=
  (wipe slot q.1,q.2.1,q.2.2.map (wipeMenus slot))

def remaining (rows : List Menus) (i : Nat) : List (Menus × Nat) :=
  rows.zipIdx.filter (fun p => p.2 != i)

def withOwner (q erased : SignQuery) (owner : Literal Nat) : SignQuery :=
  (erased.1,erased.2.1.filter (fun k => !(menu q owner).contains k),
    (remaining erased.2.2 owner.1).map Prod.fst)

def ownerTrials (q : SignQuery) (slot : Nat) : List (Literal Nat) :=
  (PairSaturation.alphabet q).filter (fun p => (menu q p).contains slot)

def trials (q : SignQuery) (slot : Nat) : List SignQuery :=
  let erased := clear q slot
  erased :: (ownerTrials q slot).map (withOwner q erased)

def settleOr (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some true) then some true else
    if answers.all (· == some false) then some false else none

def rejectEmpty (q : SignQuery) : Bool := q.2.2.any (fun p => p.1.isEmpty && p.2.isEmpty)

def decideBranch (q : SignQuery) : Option Bool :=
  if rejectEmpty q then some false else DeficitComponents.run q

def solveAt (q : SignQuery) (slot : Nat) : Option Bool :=
  if q.2.1.contains slot then none else settleOr ((trials q slot).map decideBranch)

def allSlots (q : SignQuery) : List Nat := q.2.2.flatMap (fun row => row.1 ++ row.2)

def sharedCheck (q : SignQuery) (slot : Nat) : Bool :=
  decide (2 ≤ (q.2.2.filter (fun row => row.1.contains slot || row.2.contains slot)).length)

def separators (q : SignQuery) : List Nat :=
  (allSlots q).dedup.filter (fun slot => !(q.2.1.contains slot) && sharedCheck q slot)

def settleSame (answers : List (Option Bool)) : Option Bool := (answers.find? Option.isSome).getD none

def run (q : SignQuery) : Option Bool :=
  let answer := decideBranch q
  if answer.isSome then answer else settleSame ((separators q).map (solveAt q))

private theorem wipe_exact (slot : Nat) (xs : List Nat) : (wipe slot xs).toFinset = xs.toFinset.erase slot := by
  ext k
  simp [wipe,and_comm]

private theorem clear_len (q : SignQuery) (slot : Nat) : (clear q slot).2.2.length = q.2.2.length := by
  simp [clear]

private def clearIndex (q : SignQuery) (slot : Nat) : Fin (clear q slot).2.2.length ≃ Fin q.2.2.length :=
  finCongr (clear_len q slot)

theorem clear_options (q : SignQuery) (slot : Nat) (i : Fin (clear q slot).2.2.length) (b : Bool) :
    options (clear q slot) i b = eraseSlot (options q) slot (clearIndex q slot i) b := by
  have within : i.val < q.2.2.length := (clearIndex q slot i).isLt
  have read : q.2.2[i.val]? = some q.2.2[i.val] := List.getElem?_eq_getElem within
  change (menu (clear q slot) (i.val,b)).toFinset = ((menu q (i.val,b)).toFinset).erase slot
  cases b <;> simp [menu,clear,wipeMenus,wipe_exact,List.getD_eq_getElem?_getD,read]

theorem clear_exact (q : SignQuery) (slot : Nat) :
    Feasible (clear q slot).2.1.toFinset (options (clear q slot)) ↔ Feasible q.2.1.toFinset (eraseSlot (options q) slot) := by
  change Feasible q.2.1.toFinset (options (clear q slot)) ↔ _
  rw [funext fun i => funext (clear_options q slot i)]
  exact DeficitComponents.feasible_reindex (clearIndex q slot) _ (eraseSlot (options q) slot)

private theorem remaining_get {rows : List Menus} {i : Nat} (j : Fin (remaining rows i).length) :
    let p := (remaining rows i)[j.val]
    rows[p.2]? = some p.1 ∧ p.2 ≠ i := by
  have present := List.getElem_mem (l := remaining rows i) j.isLt
  obtain ⟨seen,kept⟩ := List.mem_filter.mp present
  exact ⟨List.mem_zipIdx_iff_getElem?.mp seen,bne_iff_ne.mp kept⟩

private theorem remaining_unique (rows : List Menus) (i : Nat) : ((remaining rows i).map Prod.snd).Nodup :=
  (List.nodup_zipIdx_map_snd rows).sublist ((List.filter_sublist (l := rows.zipIdx)).map Prod.snd)

private noncomputable def remainingIndex (rows : List Menus) (i : Nat) :
    Fin (remaining rows i).length ≃ {j : Fin rows.length // j.val ≠ i} := by
  let embed (j : Fin (remaining rows i).length) : {j : Fin rows.length // j.val ≠ i} :=
    ⟨⟨((remaining rows i)[j.val]).2,(List.getElem?_eq_some_iff.mp (remaining_get j).1).1⟩,(remaining_get j).2⟩
  refine Equiv.ofBijective embed ⟨?_,?_⟩
  · intro j k same
    have eq : ((remaining rows i)[j.val]).2 = ((remaining rows i)[k.val]).2 := congrArg (fun a => a.val.val) same
    have hj : j.val < ((remaining rows i).map Prod.snd).length := by simp
    have hk : k.val < ((remaining rows i).map Prod.snd).length := by simp
    have he : ((remaining rows i).map Prod.snd)[j.val]'hj = ((remaining rows i).map Prod.snd)[k.val]'hk := by simpa
    exact Fin.ext ((List.Nodup.getElem_inj_iff (remaining_unique rows i)).mp he)
  · intro j
    have entry : (rows[j.val.val],j.val.val) ∈ rows.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.val.isLt)
    have existsEntry : (rows[j.val.val],j.val.val) ∈ remaining rows i :=
      List.mem_filter.mpr ⟨entry,bne_iff_ne.mpr j.property⟩
    obtain ⟨k,inRange,same⟩ := List.mem_iff_getElem.mp existsEntry
    exact ⟨⟨k,inRange⟩,Subtype.ext (Fin.ext (congrArg Prod.snd same))⟩

private noncomputable def ownerIndex (q : SignQuery) (slot : Nat) (i : Fin q.2.2.length) (b : Bool) :
    Fin (withOwner q (clear q slot) (i.val,b)).2.2.length ≃ {j : Fin q.2.2.length // j ≠ i} := by
  let erased := clear q slot
  let xs := remaining erased.2.2 i.val
  let sameLength : (withOwner q erased (i.val,b)).2.2.length = xs.length := List.length_map _
  exact (finCongr sameLength).trans ((remainingIndex erased.2.2 i.val).trans
    (Equiv.subtypeEquiv (clearIndex q slot) (fun j => by
      change j.val ≠ i.val ↔ (clearIndex q slot j) ≠ i
      exact ⟨fun ne eq => ne (congrArg Fin.val eq), fun ne eq => ne (Fin.ext eq)⟩)))

private theorem owner_needs (q : SignQuery) (slot : Nat) (p : Literal Nat) :
    (withOwner q (clear q slot) p).2.1.toFinset = q.2.1.toFinset \ (menu q p).toFinset := by
  ext k
  simp [withOwner,clear]

private theorem owner_options (q : SignQuery) (slot : Nat) (i : Fin q.2.2.length) (b : Bool)
    (j : Fin (withOwner q (clear q slot) (i.val,b)).2.2.length) (sgn : Bool) :
    options (withOwner q (clear q slot) (i.val,b)) j sgn = eraseSlot (options q) slot (ownerIndex q slot i b j).val sgn := by
  let erased := clear q slot
  let xs := remaining erased.2.2 i.val
  have live : j.val < xs.length := by simpa [withOwner,xs,erased] using j.isLt
  let p := xs[j.val]
  have indexed : erased.2.2[p.2]? = some p.1 := (remaining_get (i := i.val) ⟨j.val,live⟩).1
  let k : Fin erased.2.2.length := ⟨p.2,(List.getElem?_eq_some_iff.mp indexed).1⟩
  have eq : (ownerIndex q slot i b j).val = clearIndex q slot k := rfl
  rw [eq,← clear_options]
  have read : (withOwner q erased (i.val,b)).2.2.getD j.val ([],[]) = p.1 := by
    change (xs.map Prod.fst).getD j.val ([],[]) = _
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem live,p]
  have lookup : erased.2.2.getD k.val ([],[]) = p.1 := by
    change erased.2.2.getD p.2 ([],[]) = p.1
    simp only [List.getD_eq_getElem?_getD,indexed,Option.getD_some]
  change (if sgn then ((withOwner q erased (i.val,b)).2.2.getD j.val ([],[])).2
    else ((withOwner q erased (i.val,b)).2.2.getD j.val ([],[])).1).toFinset =
    (if sgn then (erased.2.2.getD k.val ([],[])).2 else (erased.2.2.getD k.val ([],[])).1).toFinset
  rw [read,lookup]

theorem withOwner_exact (q : SignQuery) (slot : Nat) (i : Fin q.2.2.length) (b : Bool) :
    Feasible (withOwner q (clear q slot) (i.val,b)).2.1.toFinset (options (withOwner q (clear q slot) (i.val,b))) ↔
      Feasible (q.2.1.toFinset \ options q i b) (fun (j : {v : Fin q.2.2.length // v ≠ i}) => eraseSlot (options q) slot j.val) := by
  rw [owner_needs,funext fun j => funext (owner_options q slot i b j)]
  exact DeficitComponents.feasible_reindex (ownerIndex q slot i b) _
    (fun j : {v : Fin q.2.2.length // v ≠ i} => eraseSlot (options q) slot j.val)

theorem ownerTrials_exact {q : SignQuery} {slot : Nat} {p : Literal Nat} : p ∈ ownerTrials q slot ↔
    ∃ i : Fin q.2.2.length, i.val = p.1 ∧ slot ∈ options q i p.2 := by
  constructor
  · intro listed
    obtain ⟨used,valid⟩ := List.mem_filter.mp listed
    exact ⟨⟨p.1,PairSaturation.alphabet_mem.mp used⟩,rfl,List.mem_toFinset.mpr (List.contains_iff_mem.mp valid)⟩
  · rintro ⟨i,same,offered⟩
    have eq : (i.val,p.2) = p := Prod.ext same rfl
    rw [← eq]
    exact List.mem_filter.mpr ⟨PairSaturation.alphabet_mem.mpr i.isLt,List.contains_iff_mem.mpr (List.mem_toFinset.mp offered)⟩

def viable (q : SignQuery) : Prop := Feasible q.2.1.toFinset (options q)

theorem trials_exact {q : SignQuery} {slot : Nat} (optional : slot ∉ q.2.1.toFinset) :
    viable q ↔ ∃ sub ∈ trials q slot, viable sub := by
  rw [viable,branch_exact optional]
  constructor
  · rintro (erased | ⟨i,b,offered,rest⟩)
    · exact ⟨clear q slot,List.mem_cons_self,(clear_exact q slot).mpr erased⟩
    · refine ⟨withOwner q (clear q slot) (i.val,b),?_,(withOwner_exact q slot i b).mpr rest⟩
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ownerTrials_exact.mpr ⟨i,rfl,offered⟩))
  · rintro ⟨sub,used,yes⟩
    rcases List.mem_cons.mp used with rfl | member
    · exact Or.inl ((clear_exact q slot).mp yes)
    · obtain ⟨p,trial,rfl⟩ := List.mem_map.mp member
      obtain ⟨i,same,allowed⟩ := ownerTrials_exact.mp trial
      have eq : (i.val,p.2) = p := Prod.ext same rfl
      have exactTrial := (withOwner_exact q slot i p.2).mp (by rwa [eq])
      exact Or.inr ⟨i,p.2,allowed,exactTrial⟩

theorem trials_count (q : SignQuery) (slot : Nat) : (trials q slot).length ≤ 2*q.2.2.length+1 := by
  simp only [trials,List.length_cons,List.length_map]
  exact Nat.succ_le_succ ((List.length_filter_le _ _).trans_eq (PairSaturation.alphabet_size q))

theorem separator_count (q : SignQuery) : (separators q).length ≤ (allSlots q).length :=
  (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le

theorem all_trials_count (q : SignQuery) :
    ((separators q).flatMap (trials q)).length ≤ (allSlots q).length * (2*q.2.2.length+1) :=
  (List.length_flatMap_le (fun slot _ => trials_count q slot)).trans
    (Nat.mul_le_mul_right _ (separator_count q))

theorem decideBranch_exact {q : SignQuery} {b : Bool} (reply : decideBranch q = some b) : b = true ↔ viable q := by
  by_cases empty : rejectEmpty q = true
  · have no : ¬ viable q := by
      rintro ⟨sign,pick,_,allowed,_⟩
      obtain ⟨p,seen,both⟩ := List.any_eq_true.mp empty
      obtain ⟨i,inRange,same⟩ := List.mem_iff_getElem.mp seen
      let j : Fin q.2.2.length := ⟨i,inRange⟩
      have lookup : q.2.2.getD i ([],[]) = p := (by simp [List.getD_eq_getElem?_getD,inRange,same])
      have noneLeft := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).1
      have noneRight := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).2
      have impossible := allowed j
      change pick j ∈ (if sign j then (q.2.2.getD i ([],[])).2 else (q.2.2.getD i ([],[])).1).toFinset at impossible
      rw [lookup,noneLeft,noneRight,ite_self] at impossible
      simp at impossible
    have answer : b = false := (Option.some.inj (by simpa only [decideBranch,ite_eq_left empty] using reply)).symm
    simp [answer,no]
  · exact DeficitComponents.run_exact (by simpa only [decideBranch,ite_eq_right empty] using reply)

theorem solveAt_exact {q : SignQuery} {slot : Nat} {b : Bool} (reply : solveAt q slot = some b) :
    b = true ↔ viable q := by
  have legal : q.2.1.contains slot ≠ true := by
    intro member
    simp only [solveAt,ite_eq_left member,reduceCtorEq] at reply
  have optional : slot ∉ q.2.1.toFinset := fun h => legal (List.contains_iff_mem.mpr (List.mem_toFinset.mp h))
  rw [trials_exact optional]
  let values := (trials q slot).map decideBranch
  have reply' : settleOr values = some b := by simpa only [solveAt,ite_eq_right legal] using reply
  by_cases reported : values.contains (some true) = true
  · have sign : b = true := (Option.some.inj (by simpa only [settleOr,ite_eq_left reported] using reply')).symm
    obtain ⟨sub,used,hit⟩ := List.mem_map.mp (List.contains_iff_mem.mp reported)
    exact ⟨fun _ => ⟨sub,used,(decideBranch_exact hit).mp rfl⟩,fun _ => sign⟩
  · have all : values.all (· == some false) = true := by
      by_contra unready
      simp only [settleOr,ite_eq_right reported,ite_eq_right unready,reduceCtorEq] at reply'
    have sign : b = false := (Option.some.inj (by simpa only [settleOr,ite_eq_right reported,ite_eq_left all] using reply')).symm
    refine ⟨fun yes => by simp [sign] at yes,?_⟩
    rintro ⟨sub,used,yes⟩
    have declines : decideBranch sub = some false := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem used))
    exact Bool.noConfusion ((decideBranch_exact declines).mpr yes)

theorem run_exact {q : SignQuery} {b : Bool} (reply : run q = some b) : b = true ↔ viable q := by
  by_cases first : (decideBranch q).isSome = true
  · exact decideBranch_exact (by simpa only [run,ite_eq_left first] using reply)
  · let values := (separators q).map (solveAt q)
    have seen : settleSame values = some b := by simpa only [run,ite_eq_right first] using reply
    have exactFind : values.find? Option.isSome = some (some b) := by
      unfold settleSame at seen
      cases h : values.find? Option.isSome <;> simp_all
    obtain ⟨slot,_,hit⟩ := List.mem_map.mp (List.mem_of_find?_eq_some exactFind)
    exact solveAt_exact hit

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator
