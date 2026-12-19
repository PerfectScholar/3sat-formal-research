import ResidualSignedChoiceHallRequiredLock
import ResidualSignedChoiceHallConnectedBarrierNative
import ResidualSignedChoiceHallOptionalSeparatorNative

/-! Make the shared position mandatory while reserving it for a tight pair of helpers. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock

open Cslib.Logic.PL
open OccurrenceBarrier (query fromThreeSAT TwoSlots mem_rowSlots query_options)
open OccurrenceBarrier.Connected (attach paddedInput connectedImage)
open DeficitComponents (cells split coverGate subQuery)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components (Cell components merge resources touches)
open PairSaturation (menu options)

set_option maxHeartbeats 1500000

def helper (h z : Nat) : List Nat × List Nat := ([h,z],[h,z])

def lock (q : SignQuery) (h z : Nat) : SignQuery :=
  (h :: z :: q.1,h :: z :: q.2.1,q.2.2 ++ [helper h z,helper h z])

theorem lock_length (q : SignQuery) (h z : Nat) : (lock q h z).2.2.length = q.2.2.length + 2 := by
  simp [lock]

private def lockIndex (q : SignQuery) (h z : Nat) : (Fin q.2.2.length ⊕ Bool) ≃ Fin (lock q h z).2.2.length :=
  ((Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv).trans (finCongr (lock_length q h z).symm)

theorem lock_options (q : SignQuery) (h z : Nat) (i : Fin q.2.2.length ⊕ Bool) (b : Bool) :
    options (lock q h z) (lockIndex q h z i) b = locked (options q) h z i b := by
  have readLeft (i : Fin q.2.2.length) : (lock q h z).2.2.getD i.val ([],[]) = q.2.2.getD i.val ([],[]) := by
    simp only [lock,List.getD_eq_getElem?_getD,List.getElem?_append_left i.isLt]
  have readRight (i : Fin 2) : (lock q h z).2.2.getD (q.2.2.length + i.val) ([],[]) = helper h z := by
    have eq : q.2.2.length + i.val - q.2.2.length = i.val := by omega
    simp only [lock,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),eq]
    have below := i.isLt
    interval_cases i.val <;> simp
  cases i with
  | inl j =>
    change (if b then ((lock q h z).2.2.getD j.val ([],[])).2 else ((lock q h z).2.2.getD j.val ([],[])).1).toFinset = _
    rw [readLeft]
    rfl
  | inr j =>
    change (if b then ((lock q h z).2.2.getD (q.2.2.length+(finTwoEquiv.symm j).val) ([],[])).2
      else ((lock q h z).2.2.getD (q.2.2.length+(finTwoEquiv.symm j).val) ([],[])).1).toFinset = _
    rw [readRight]
    cases b <;> simp [helper,locked]

theorem lock_exact {q : SignQuery} {h z : Nat} (different : h ≠ z) (outsideH : h ∉ q.2.1.toFinset)
    (outsideZ : z ∉ q.2.1.toFinset) :
    Feasible (lock q h z).2.1.toFinset (options (lock q h z)) ↔
      Feasible q.2.1.toFinset (fun i b => options q i b \ ({h,z} : Finset Nat)) := by
  have eq := DeficitComponents.feasible_reindex (lockIndex q h z) (lock q h z).2.1.toFinset (options (lock q h z))
  have shape : (lock q h z).2.1.toFinset = insert h (insert z q.2.1.toFinset) := by simp [lock]
  rw [shape,funext fun i => funext (lock_options q h z i)] at eq
  rw [shape]
  exact eq.symm.trans (locked_exact different outsideH outsideZ)

def hub (f : CNF Nat) : Nat := (connectedImage f).2.1.length

def hardImage (f : CNF Nat) : SignQuery := lock (connectedImage f) (hub f) (hub f+1)

private theorem old_range (f : CNF Nat) : (connectedImage f).2.1 = List.range (hub f) := by
  simp [hub,connectedImage,attach,fromThreeSAT,query]

private theorem not_old (f : CNF Nat) : hub f ∉ (connectedImage f).2.1.toFinset := by
  rw [old_range]
  simp

private theorem above_old (f : CNF Nat) : hub f+1 ∉ (connectedImage f).2.1.toFinset := by
  rw [old_range]
  simp

private theorem raw_required {V : Type} [DecidableEq V] (g : CNF V) (i : Fin (query g).2.2.length) (b : Bool) :
    options (query g) i b ⊆ (query g).2.1.toFinset := by
  intro k hit
  rw [query_options] at hit
  obtain ⟨bound,_⟩ := mem_rowSlots.mp hit
  exact List.mem_toFinset.mpr (List.mem_range.mpr bound)

private theorem attach_support {q : SignQuery} (domain : ∀ i b, options q i b ⊆ q.2.1.toFinset)
    (j : Fin (attach q).2.2.length) (b : Bool) : options (attach q) j b ⊆ insert q.2.1.length q.2.1.toFinset := by
  obtain ⟨i,rfl⟩ := (OccurrenceBarrier.Connected.moved q).surjective j
  unfold options
  rw [OccurrenceBarrier.Connected.attach_menu]
  unfold OccurrenceBarrier.Connected.addSlot
  split
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert _ (domain i b)
  · exact (domain i b).trans (Finset.subset_insert _ _)

private theorem old_domains (f : CNF Nat) (j : Fin (connectedImage f).2.2.length) (b : Bool) :
    options (connectedImage f) j b ⊆ insert (hub f) (connectedImage f).2.1.toFinset :=
  attach_support (q := fromThreeSAT (paddedInput f)) (raw_required (paddedInput f).toThreeOccurrence) j b

private theorem restore_menus (f : CNF Nat) (i : Fin (fromThreeSAT (paddedInput f)).2.2.length) (b : Bool) :
    options (connectedImage f) (OccurrenceBarrier.Connected.moved (fromThreeSAT (paddedInput f)) i) b \
      ({hub f,hub f+1} : Finset Nat) = options (fromThreeSAT (paddedInput f)) i b := by
  ext k
  have domain := raw_required ((paddedInput f).toThreeOccurrence) i b
  let q := fromThreeSAT (paddedInput f)
  have fresh : q.2.1.length ∉ q.2.1.toFinset := not_old f
  constructor
  · intro remains
    obtain ⟨offered,notLock⟩ := Finset.mem_sdiff.mp remains
    have needs : k ∈ (fromThreeSAT (paddedInput f)).2.1.toFinset := by
      rcases Finset.mem_insert.mp (old_domains f _ _ offered) with rfl | inOld
      · exact (notLock (Finset.mem_insert_self _ _)).elim
      · exact inOld
    exact (OccurrenceBarrier.Connected.attach_required (q := q) fresh i b needs).mp offered
  · intro offered
    have needs : k ∈ (connectedImage f).2.1.toFinset := domain offered
    refine Finset.mem_sdiff.mpr ⟨OccurrenceBarrier.Connected.attach_subset _ i b offered,?_⟩
    intro lockedSlot
    rcases Finset.mem_insert.mp lockedSlot with rfl | tail
    · exact not_old f needs
    · exact above_old f (Finset.mem_singleton.mp tail ▸ needs)

theorem hardImage_exact (f : CNF Nat) : Feasible (hardImage f).2.1.toFinset (options (hardImage f)) ↔ f.Satisfiable := by
  have h : hub f ≠ hub f+1 := by omega
  rw [hardImage,lock_exact h (not_old f) (above_old f),← OccurrenceBarrier.Connected.padded_sat f,
    ← OccurrenceBarrier.fromThreeSAT_exact (paddedInput f)]
  let original := fromThreeSAT (paddedInput f)
  let e := OccurrenceBarrier.Connected.moved original
  have changeOpts := DeficitComponents.feasible_reindex e (connectedImage f).2.1.toFinset
    (fun i b => options (connectedImage f) i b \ ({hub f,hub f+1} : Finset Nat))
  rw [funext fun i => funext (restore_menus f i)] at changeOpts
  exact changeOpts.symm

theorem hardImage_twoSlots (f : CNF Nat) : TwoSlots (hardImage f) := by
  intro i b
  obtain ⟨j,rfl⟩ := (lockIndex (connectedImage f) (hub f) (hub f+1)).surjective i
  change (options (lock (connectedImage f) (hub f) (hub f+1)) _ b).card ≤ 2
  rw [lock_options]
  cases j with
  | inl p => exact OccurrenceBarrier.Connected.connectedImage_twoSlots f p b
  | inr p => exact (Finset.card_insert_le _ _).trans (by simp)

theorem hardImage_all_required (f : CNF Nat) (i : Fin (hardImage f).2.2.length) (b : Bool) :
    options (hardImage f) i b ⊆ (hardImage f).2.1.toFinset := by
  obtain ⟨j,rfl⟩ := (lockIndex (connectedImage f) (hub f) (hub f+1)).surjective i
  change options (lock (connectedImage f) (hub f) (hub f+1)) _ b ⊆ _
  rw [lock_options]
  cases j with
  | inl p =>
    intro k hit
    have old : k = hub f ∨ k ∈ (connectedImage f).2.1.toFinset := Finset.mem_insert.mp (old_domains f p b hit)
    change k ∈ (hub f :: (hub f+1) :: (connectedImage f).2.1).toFinset
    simp only [List.toFinset_cons,Finset.mem_insert]
    exact old.imp_right Or.inr
  | inr p =>
    intro k hit
    change k ∈ ({hub f,hub f+1} : Finset Nat) at hit
    change k ∈ (hub f :: (hub f+1) :: (connectedImage f).2.1).toFinset
    simp only [List.toFinset_cons,Finset.mem_insert,Finset.mem_singleton] at hit ⊢
    exact hit.imp_right Or.inl

theorem hardImage_deficit (f : CNF Nat) :
    (hardImage f).2.1.toFinset.card + 4 ≤ 2 * (hardImage f).2.2.length := by
  have old := OccurrenceBarrier.Connected.connectedImage_deficit f
  have outside : hub f ∉ insert (hub f+1) (connectedImage f).2.1.toFinset := by
    simp [not_old f]
  simp only [hardImage,lock,List.toFinset_cons,Finset.card_insert_of_notMem outside,
    Finset.card_insert_of_notMem (above_old f)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem listed_slots {q : SignQuery} {k : Nat} : k ∈ OptionalSeparator.allSlots q ↔ ∃ i b, k ∈ options q i b := by
  constructor
  · intro listed
    obtain ⟨row,present,found⟩ := List.mem_flatMap.mp listed
    obtain ⟨i,under,eq⟩ := List.mem_iff_getElem.mp present
    let j : Fin q.2.2.length := ⟨i,under⟩
    have atRow : q.2.2.getD i ([],[]) = row := by simp [List.getD_eq_getElem?_getD,under,eq]
    rcases List.mem_append.mp found with lo | hi
    · refine ⟨j,false,?_⟩
      change k ∈ (q.2.2.getD i ([],[])).1.toFinset
      rw [atRow]
      exact List.mem_toFinset.mpr lo
    · refine ⟨j,true,?_⟩
      change k ∈ (q.2.2.getD i ([],[])).2.toFinset
      rw [atRow]
      exact List.mem_toFinset.mpr hi
  · rintro ⟨i,b,hit⟩
    have atRow : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD,i.isLt]
    refine List.mem_flatMap.mpr ⟨q.2.2[i.val],List.getElem_mem i.isLt,?_⟩
    cases b
    · exact List.mem_append_left _ (by simpa [options,menu,atRow] using hit)
    · exact List.mem_append_right _ (by simpa [options,menu,atRow] using hit)

theorem resources_slots {q : SignQuery} {k : Nat} : Sum.inl k ∈ resources (cells q) ↔ k ∈ OptionalSeparator.allSlots q := by
  constructor
  · intro seen
    obtain ⟨c,inCells,used⟩ := List.mem_flatMap.mp seen
    obtain ⟨p,zipped,rfl⟩ := List.mem_map.mp inCells
    have atRow : p.1 ∈ q.2.2 := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp zipped)
    have lit : k ∈ p.1.1 ++ p.1.2 := by simpa [DeficitComponents.tag] using used
    exact List.mem_flatMap.mpr ⟨p.1,atRow,lit⟩
  · intro listed
    obtain ⟨row,present,used⟩ := List.mem_flatMap.mp listed
    obtain ⟨i,within,eq⟩ := List.mem_iff_getElem.mp present
    have place : (row,i) ∈ q.2.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [within,eq])
    exact List.mem_flatMap.mpr ⟨DeficitComponents.tag (row,i),List.mem_map_of_mem place,by simpa [DeficitComponents.tag] using used⟩

private theorem hub_visible (f : CNF Nat) : hub f ∈ OptionalSeparator.allSlots (connectedImage f) := by
  let q := fromThreeSAT (paddedInput f)
  have d := OccurrenceBarrier.Connected.connectedImage_deficit f
  have len : (connectedImage f).2.2.length = q.2.2.length := by simp [connectedImage,attach,q]
  have existsRow : 0 < q.2.2.length := by omega
  let i : Fin q.2.2.length := ⟨0,existsRow⟩
  have cap : (options q i false).card + (options q i true).card ≤ 3 :=
    OccurrenceBarrier.reduction_menu_sum (paddedInput f) i
  have chosen : ∃ b, (menu q (i.val,b)).dedup.length ≤ 1 := by
    simp only [PairSaturation.dedup_count]
    by_cases low : (options q i false).card ≤ 1
    · exact ⟨false,low⟩
    · exact ⟨true,by
        change (options q i true).card ≤ 1
        omega⟩
  obtain ⟨b,short⟩ := chosen
  let j := OccurrenceBarrier.Connected.moved q i
  refine listed_slots.mpr ⟨j,b,?_⟩
  change q.2.1.length ∈ (menu (attach q) (j.val,b)).toFinset
  rw [OccurrenceBarrier.Connected.attach_menu]
  simp [OccurrenceBarrier.Connected.addSlot,short]

private def helperCell (h z i : Nat) : Cell := DeficitComponents.tag (helper h z,i)

private theorem lock_cells (q : SignQuery) (h z : Nat) :
    cells (lock q h z) = cells q ++ [helperCell h z q.2.2.length,helperCell h z (q.2.2.length+1)] := by
  simp [cells,lock,List.zipIdx_append,helperCell]

private theorem append_connected (q : SignQuery) (h z : Nat) (alone : split q = [(cells q).reverse])
    (present : Sum.inl h ∈ resources (cells q)) : split (lock q h z) = [(cells (lock q h z)).reverse] := by
  let c := helperCell h z q.2.2.length
  let d := helperCell h z (q.2.2.length+1)
  let old := (cells q).reverse
  have intoOld : Sum.inl h ∈ resources old := by
    obtain ⟨cell,seen,hit⟩ := List.mem_flatMap.mp present
    exact List.mem_flatMap.mpr ⟨cell,List.mem_reverse.mpr seen,hit⟩
  have first : Sum.inl h ∈ c.2.flatten := by simp [c,helperCell,DeficitComponents.tag,helper]
  have second : Sum.inl h ∈ d.2.flatten := by simp [d,helperCell,DeficitComponents.tag,helper]
  have joinFirst : touches c old = true := List.any_eq_true.mpr ⟨_,first,List.contains_iff_mem.mpr intoOld⟩
  have joinSecond : touches d (c :: old) = true := List.any_eq_true.mpr ⟨_,second,List.contains_iff_mem.mpr
    (List.mem_flatMap.mpr ⟨c,List.mem_cons_self,first⟩)⟩
  have previous : (cells q).foldl merge [] = [old] := alone
  rw [split,lock_cells,components,List.foldl_append,previous]
  change merge (merge [old] c) d = _
  rw [show merge [old] c = [c :: old] by simp [merge,joinFirst],
    show merge [c :: old] d = [d :: c :: old] by simp [merge,joinSecond]]
  simp [c,d,old,List.reverse_append]

theorem hardImage_split (f : CNF Nat) : split (hardImage f) = [(cells (hardImage f)).reverse] :=
  append_connected _ _ _ (OccurrenceBarrier.Connected.connectedImage_split f) (resources_slots.mpr (hub_visible f))

theorem hardImage_cover (f : CNF Nat) : coverGate (hardImage f) = true := by
  let q := connectedImage f
  let h := hub f
  let z := h+1
  have source := OccurrenceBarrier.Connected.connectedImage_cover f
  change coverGate (lock q h z) = true
  apply List.all_eq_true.mpr
  intro k needed
  change k ∈ h :: z :: q.2.1 at needed
  apply List.contains_iff_mem.mpr
  apply resources_slots.mpr
  simp only [OptionalSeparator.allSlots,lock,List.flatMap_append,List.mem_append]
  rcases List.mem_cons.mp needed with rfl | rest
  · exact Or.inr (by simp [helper])
  · rcases List.mem_cons.mp rest with rfl | fromOld
    · exact Or.inr (by simp [helper])
    · exact Or.inl (resources_slots.mp (List.contains_iff_mem.mp (List.all_eq_true.mp source k fromOld)))

private theorem single_component_declines (q : SignQuery) (all : coverGate q = true)
    (alone : split q = [(cells q).reverse]) (wide : q.2.1.toFinset.card + 2 ≤ 2*q.2.2.length) :
    DeficitComponents.run q = none := by
  let part := subQuery q (cells q).reverse
  have demands : part.2.1 = q.2.1 := by
    apply List.filter_eq_self.mpr
    intro k needed
    have raw := List.contains_iff_mem.mp (List.all_eq_true.mp all k needed)
    obtain ⟨c,saw,hit⟩ := List.mem_flatMap.mp raw
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨c,List.mem_reverse.mpr saw,hit⟩)
  have vars : part.2.2.length = q.2.2.length := by simp [part,subQuery,cells]
  have no0 : PairSaturation.gate part ≠ true := by
    intro yes
    have size := ((PairSaturation.gate_exact _).mp yes).1
    rw [Fintype.card_fin,demands,vars] at size
    omega
  have no1 : PairSaturation.oneGate part ≠ true := by
    intro yes
    have size := ((PairSaturation.oneGate_exact _).mp yes).1
    rw [demands,vars] at size
    omega
  rw [DeficitComponents.run,ite_eq_left all,alone,List.map_cons,List.map_nil]
  change DeficitComponents.settle [DeficitComponents.localSolve part] = none
  rw [DeficitComponents.localSolve,ite_eq_right no0,PairSaturation.decideOne,ite_eq_right no1]
  rfl

theorem hardImage_no_separator (f : CNF Nat) : OptionalSeparator.separators (hardImage f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k listed accept
  obtain ⟨i,b,hit⟩ := listed_slots.mp (List.mem_dedup.mp listed)
  have demanded := List.mem_toFinset.mp (hardImage_all_required f i b hit)
  simp at accept
  exact accept.1 demanded

private theorem addSlot_nonempty (h : Nat) (xs : List Nat) : (OccurrenceBarrier.Connected.addSlot h xs).isEmpty = false := by
  cases xs with
  | nil => rfl
  | cons x xs => unfold OccurrenceBarrier.Connected.addSlot; split <;> rfl

theorem hardImage_no_empty (f : CNF Nat) : OptionalSeparator.rejectEmpty (hardImage f) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,inRows,both⟩ := List.any_eq_true.mp yes
  change p ∈ ((connectedImage f).2.2 ++ [helper (hub f) (hub f+1),helper (hub f) (hub f+1)]) at inRows
  rcases List.mem_append.mp inRows with old | recent
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp old
    have impossible := (Bool.and_eq_true_iff.mp both).1
    rw [addSlot_nonempty] at impossible
    contradiction
  · have eq : p = helper (hub f) (hub f+1) := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using recent
    subst p
    simp [helper] at both

theorem hardImage_fixed (f : CNF Nat) : OptionalSeparator.run (hardImage f) = none := by
  have gap := hardImage_deficit f
  have declined := single_component_declines _ (hardImage_cover f) (hardImage_split f) (show
    (hardImage f).2.1.toFinset.card + 2 ≤ 2*(hardImage f).2.2.length by omega)
  rw [OptionalSeparator.run,OptionalSeparator.decideBranch,hardImage_no_empty,declined,hardImage_no_separator]
  rfl

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock
