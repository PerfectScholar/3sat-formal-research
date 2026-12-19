import ResidualSignedChoiceHallOccurrenceBarrierNative
import ResidualSignedChoiceHallDeficitComponentNative

/-! A common optional slot joins the support without changing any required coverage. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier.Connected

open Cslib.Logic.PL
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components resources touches merge)
open DeficitComponents (cells split coverGate localSolve subQuery)

def addSlot (h : Nat) (xs : List Nat) : List Nat :=
  if xs.dedup.length ≤ 1 then h :: xs else xs

def attach (q : SignQuery) : SignQuery :=
  let h := q.2.1.length
  (h :: q.1,q.2.1,q.2.2.map (fun row => (addSlot h row.1,addSlot h row.2)))

private theorem attach_length (q : SignQuery) : (attach q).2.2.length = q.2.2.length := by simp [attach]

def moved (q : SignQuery) : Fin q.2.2.length ≃ Fin (attach q).2.2.length := finCongr (attach_length q).symm

theorem attach_menu (q : SignQuery) (i : Fin q.2.2.length) (b : Bool) :
    PairSaturation.menu (attach q) ((moved q i).val,b) = addSlot q.2.1.length (PairSaturation.menu q (i.val,b)) := by
  change (if b then ((attach q).2.2.getD i.val ([],[])).2 else ((attach q).2.2.getD i.val ([],[])).1) = _
  cases b <;> simp [PairSaturation.menu,attach,List.getD_eq_getElem?_getD]

theorem attach_subset (q : SignQuery) (i : Fin q.2.2.length) (b : Bool) :
    PairSaturation.options q i b ⊆ PairSaturation.options (attach q) (moved q i) b := by
  unfold PairSaturation.options
  rw [attach_menu]
  intro k used
  simp only [List.mem_toFinset] at used ⊢
  unfold addSlot
  split
  · exact List.mem_cons_of_mem _ used
  · exact used

theorem attach_required {q : SignQuery} (fresh : q.2.1.length ∉ q.2.1.toFinset)
    (i : Fin q.2.2.length) (b : Bool) {k : Nat} (needed : k ∈ q.2.1.toFinset) :
    k ∈ PairSaturation.options (attach q) (moved q i) b ↔ k ∈ PairSaturation.options q i b := by
  refine ⟨fun hit => ?_,fun hit => attach_subset q i b hit⟩
  unfold PairSaturation.options at hit ⊢
  rw [attach_menu] at hit
  have different : k ≠ q.2.1.length := fun eq => fresh (eq ▸ needed)
  unfold addSlot at hit
  split at hit
  · exact (by simpa [List.mem_toFinset,List.mem_cons,different] using hit)
  · exact hit

theorem attach_preserves {q : SignQuery} (yes : Feasible q.2.1.toFinset (PairSaturation.options q)) :
    Feasible (attach q).2.1.toFinset (PairSaturation.options (attach q)) := by
  obtain ⟨sgn,pick,inj,allow,cover⟩ := yes
  let e := moved q
  refine ⟨sgn ∘ e.symm,pick ∘ e.symm,inj.comp e.symm.injective,fun i => ?_,fun k needed => ?_⟩
  · obtain ⟨j,rfl⟩ := e.surjective i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using attach_subset q j _ (allow j)
  · obtain ⟨i,used⟩ := cover _ needed
    exact ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using attach_subset q i _ used⟩

theorem attach_cover {q : SignQuery} (fresh : q.2.1.length ∉ q.2.1.toFinset)
    {sgn : Fin (attach q).2.2.length → Bool}
    (yes : Covers (attach q).2.1.toFinset (fun i => PairSaturation.options (attach q) i (sgn i))) :
    Covers q.2.1.toFinset (fun i => PairSaturation.options q i (sgn (moved q i))) := by
  intro k needed
  obtain ⟨i,used⟩ := yes _ needed
  obtain ⟨j,rfl⟩ := (moved q).surjective i
  exact ⟨j,(attach_required fresh j _ needed).mp used⟩

theorem attach_twoSlots {q : SignQuery} (short : TwoSlots q) : TwoSlots (attach q) := by
  intro i b
  obtain ⟨j,rfl⟩ := (moved q).surjective i
  unfold PairSaturation.options
  rw [attach_menu]
  unfold addSlot
  split
  · rename_i fits
    rw [PairSaturation.dedup_count] at fits
    rw [List.toFinset_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ fits)
  · exact short j b

private theorem every_cell_shares {q : SignQuery}
    (bound : ∀ i,(PairSaturation.options q i false).card + (PairSaturation.options q i true).card ≤ 3) :
    ∀ c ∈ cells (attach q), Sum.inl q.2.1.length ∈ c.2.flatten := by
  intro c placed
  obtain ⟨p,listed,rfl⟩ := List.mem_map.mp placed
  obtain ⟨within,row⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp listed)
  let idx : Fin q.2.2.length := ⟨p.2,within.trans_le (attach_length q).le⟩
  have size := bound idx
  have fits : (PairSaturation.menu q (p.2,false)).dedup.length ≤ 1 ∨
      (PairSaturation.menu q (p.2,true)).dedup.length ≤ 1 := by
    simp only [PairSaturation.dedup_count]
    change (PairSaturation.options q idx false).card ≤ 1 ∨ (PairSaturation.options q idx true).card ≤ 1
    omega
  have pair : (attach q).2.2[p.2] =
      (addSlot q.2.1.length (PairSaturation.menu q (p.2,false)),
       addSlot q.2.1.length (PairSaturation.menu q (p.2,true))) := by
    have index := idx.isLt
    simp [attach,PairSaturation.menu,List.getD_eq_getElem?_getD,idx,List.getElem?_eq_getElem index]
  rw [pair] at row
  simp only [DeficitComponents.tag,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [← row]
  rcases fits with lo | hi
  · simp [addSlot,lo]
  · simp [addSlot,hi]

private theorem shared_split {cs : Family} {h : Nat} (nonempty : cs ≠ [])
    (shared : ∀ c ∈ cs, Sum.inl h ∈ c.2.flatten) : components cs = [cs.reverse] := by
  have fold (more done : Family) (has : Sum.inl h ∈ resources done)
      (later : ∀ c ∈ more, Sum.inl h ∈ c.2.flatten) : more.foldl merge [done] = [more.reverse ++ done] := by
    induction more generalizing done with
    | nil => rfl
    | cons c tail ih =>
      have found := later c List.mem_cons_self
      have touch : touches c done = true := List.any_eq_true.mpr
        ⟨Sum.inl h,found,List.contains_iff_mem.mpr has⟩
      have put : merge [done] c = [c :: done] := by simp [merge,touch]
      rw [List.foldl_cons,put,ih (c :: done) (List.mem_flatMap.mpr ⟨c,List.mem_cons_self,found⟩)
        (fun x used => later x (List.mem_cons_of_mem _ used))]
      simp
  cases cs with
  | nil => contradiction
  | cons first tail =>
    have used := shared first List.mem_cons_self
    unfold components
    rw [List.foldl_cons,show merge [] first = [[first]] by rfl,fold tail [first]
      (List.mem_flatMap.mpr ⟨first,List.mem_cons_self,used⟩) (fun x h => shared x (List.mem_cons_of_mem _ h))]
    simp

theorem attach_connected {q : SignQuery} (nonempty : 0 < q.2.2.length)
    (bound : ∀ i,(PairSaturation.options q i false).card + (PairSaturation.options q i true).card ≤ 3) :
    split (attach q) = [(cells (attach q)).reverse] := by
  have shape : cells (attach q) ≠ [] := by
    intro empty
    have length := congrArg (List.length (α := Cell)) empty
    simp only [cells,List.length_map,List.length_zipIdx,List.length_nil,attach_length] at length
    omega
  exact shared_split shape (every_cell_shares bound)

def taut : Clause Nat := [(0,false),(0,true),(0,false)]

def nonemptyInput (f : CNF Nat) : CNF Nat :=
  if f.any List.isEmpty then [[(0,false)],[(0,true)]] else f

def paddedInput (f : CNF Nat) : CNF Nat := taut :: nonemptyInput f

theorem padded_sat (f : CNF Nat) : (paddedInput f).Satisfiable ↔ f.Satisfiable := by
  have holds (a : Nat → Bool) : taut.eval a = true := by cases h : a 0 <;> simp [taut,h]
  have tautFree : (paddedInput f).Satisfiable ↔ (nonemptyInput f).Satisfiable := by
    simp only [CNF.Satisfiable,paddedInput,CNF.eval_cons,holds,Bool.true_and]
  rw [tautFree]
  by_cases empty : f.any List.isEmpty = true
  · have impossible : ¬ f.Satisfiable := by
      rintro ⟨a,yes⟩
      obtain ⟨c,listed,nil⟩ := List.any_eq_true.mp empty
      obtain rfl := List.isEmpty_iff.mp nil
      have result := (CNF.eval_eq_true_iff ..).mp yes _ listed
      simp at result
    rw [nonemptyInput,ite_eq_left empty]
    simp only [impossible,iff_false]
    rintro ⟨a,yes⟩
    cases h : a 0 <;> simp [h] at yes
  · rw [nonemptyInput,ite_eq_right empty]

theorem padded_nonempty (f : CNF Nat) (c : Clause Nat) (found : c ∈ paddedInput f) : c ≠ [] := by
  rcases List.mem_cons.mp found with rfl | rest
  · simp [taut]
  · by_cases empty : f.any List.isEmpty = true
    · simp [nonemptyInput,empty] at rest
      rcases rest with rfl | rfl <;> simp
    · rw [nonemptyInput,ite_eq_right empty] at rest
      rintro rfl
      exact empty (List.any_eq_true.mpr ⟨[],rest,rfl⟩)

def connectedImage (f : CNF Nat) : SignQuery := attach (fromThreeSAT (paddedInput f))

theorem connectedImage_exact (f : CNF Nat) : Feasible (connectedImage f).2.1.toFinset
    (PairSaturation.options (connectedImage f)) ↔ f.Satisfiable := by
  rw [← padded_sat f]
  constructor
  · rintro ⟨_,_,_,_,covered⟩
    have fresh : (fromThreeSAT (paddedInput f)).2.1.length ∉ (fromThreeSAT (paddedInput f)).2.1.toFinset := by
      simp [fromThreeSAT,query]
    exact (CNF.satisfiable_toThreeOccurrence _).mp (query_cover_sound _ (attach_cover fresh covered))
  · intro sat
    exact attach_preserves ((fromThreeSAT_exact _).mpr sat)

theorem connectedImage_twoSlots (f : CNF Nat) : TwoSlots (connectedImage f) :=
  attach_twoSlots (fromThreeSAT_twoSlots (paddedInput f))

private theorem nonempty_many_lits (f : CNF Nat) (all : ∀ c ∈ f, c ≠ []) : f.length ≤ f.vars.length := by
  induction f with
  | nil => simp [CNF.vars]
  | cons c tail ih =>
    have atLeast : 0 < c.length := List.length_pos_iff.mpr (all c List.mem_cons_self)
    have later := ih (fun r hr => all r (List.mem_cons_of_mem _ hr))
    change tail.length ≤ (tail.flatten.map Prod.fst).length at later
    simp only [List.length_cons,CNF.vars,List.flatten_cons,List.map_append,List.length_append,List.length_map] at later ⊢
    omega

private theorem enough_lits (f : CNF Nat) : (paddedInput f).length + 2 ≤ (paddedInput f).vars.length := by
  have good : ∀ c ∈ nonemptyInput f, c ≠ [] := fun c h => padded_nonempty f c (List.mem_cons_of_mem _ h)
  have le := nonempty_many_lits _ good
  change (nonemptyInput f).length ≤ ((nonemptyInput f).flatten.map Prod.fst).length at le
  simp only [paddedInput,taut,List.length_cons,CNF.vars,List.flatten_cons,List.map_append,List.length_append,
    List.length_map,List.length_nil] at le ⊢
  omega

private theorem row_and_var_counts (f : CNF Nat) :
    (connectedImage f).2.2.length = (paddedInput f).vars.length ∧
    (connectedImage f).2.1.toFinset.card = (paddedInput f).length + (paddedInput f).vars.length := by
  constructor
  · rw [connectedImage,attach_length]
    change (((paddedInput f).toThreeOccurrence.distinctVars).map _).length = _
    rw [List.length_map]
    have same : (paddedInput f).toThreeOccurrence.distinctVars.toFinset = (paddedInput f).toThreeOccurrence.vars.toFinset := by
      ext x
      simp [CNF.mem_distinctVars]
    rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),same]
    exact CNF.numVars_toThreeOccurrence (paddedInput f)
  · change (List.range (paddedInput f).toThreeOccurrence.length).toFinset.card = _
    rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range,CNF.length_toThreeOccurrence]

theorem connectedImage_deficit (f : CNF Nat) :
    (connectedImage f).2.1.toFinset.card + 2 ≤ 2 * (connectedImage f).2.2.length := by
  have ⟨vars,rows⟩ := row_and_var_counts f
  have gap := enough_lits f
  omega

theorem connectedImage_split (f : CNF Nat) : split (connectedImage f) = [(cells (connectedImage f)).reverse] := by
  have gap := connectedImage_deficit f
  apply attach_connected
  · rw [connectedImage,attach_length] at gap
    omega
  · exact reduction_menu_sum (paddedInput f)

private theorem copied_nonempty (f : CNF Nat) (c : Clause (Copy Nat))
    (used : c ∈ (paddedInput f).toThreeOccurrence) : c ≠ [] := by
  rcases List.mem_append.mp used with source | cycle
  · obtain ⟨row,listed,same⟩ := List.mem_map.mp source
    have actual := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp listed)
    have le := List.length_pos_iff.mpr (padded_nonempty f row.1 actual)
    have length : c.length = row.1.length := by
      rw [← same,List.length_map,List.length_zipIdx]
    exact List.length_pos_iff.mp (length.symm ▸ le)
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp cycle
    have length := CNF.length_of_mem_implicationCycle _ inside
    exact List.length_pos_iff.mp (by omega)

set_option maxHeartbeats 1500000 in
theorem connectedImage_cover (f : CNF Nat) : coverGate (connectedImage f) = true := by
  apply List.all_eq_true.mpr
  let q := connectedImage f
  let g := (paddedInput f).toThreeOccurrence
  let raw := query g
  intro k used
  have index : k < g.length := List.mem_range.mp used
  have available : g[k] ≠ [] := copied_nonempty f _ (List.getElem_mem index)
  obtain ⟨l,found⟩ := List.exists_mem_of_ne_nil _ available
  have listed : l.1 ∈ g.distinctVars := by
    rw [CNF.mem_distinctVars]
    exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨g[k],List.getElem_mem index,found⟩,rfl⟩
  obtain ⟨i,same⟩ := (varAt_scope g).mpr listed
  let j := moved raw i
  have kept : k ∈ PairSaturation.options q j l.2 := by
    apply attach_subset raw i l.2
    rw [query_options,same]
    exact mem_rowSlots.mpr ⟨index,by simpa using found⟩
  have rowTag : (q.2.2[j.val],j.val) ∈ q.2.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
    (List.getElem?_eq_getElem j.isLt)
  have containsLit : k ∈ if l.2 then q.2.2[j.val].2 else q.2.2[j.val].1 := by
    have h : j.val < q.2.2.length := j.isLt
    have loc : q.2.2[j.val]? = some q.2.2[j.val] := List.getElem?_eq_getElem h
    have lookup : q.2.2.getD j.val ([],[]) = q.2.2[j.val] := by
      rw [List.getD_eq_getElem?_getD,loc]
      rfl
    change k ∈ (if l.2 then (q.2.2.getD j.val ([],[])).2 else (q.2.2.getD j.val ([],[])).1).toFinset at kept
    rw [lookup] at kept
    exact List.mem_toFinset.mp kept
  apply List.contains_iff_mem.mpr
  refine List.mem_flatMap.mpr ⟨DeficitComponents.tag (q.2.2[j.val],j.val),List.mem_map_of_mem rowTag,?_⟩
  simp only [DeficitComponents.tag,List.flatten_cons,List.flatten_nil,List.append_nil]
  apply List.mem_map_of_mem
  cases b : l.2
  · exact List.mem_append_left _ (by simpa [b] using containsLit)
  · exact List.mem_append_right _ (by simpa [b] using containsLit)

theorem connectedImage_fixed (f : CNF Nat) : DeficitComponents.run (connectedImage f) = none := by
  let q := connectedImage f
  let block := (cells q).reverse
  let localQuery := subQuery q block
  have cover : coverGate q = true := connectedImage_cover f
  have rows : localQuery.2.1 = q.2.1 := by
    apply List.filter_eq_self.mpr
    intro k needed
    have used := List.all_eq_true.mp cover k needed
    rw [List.contains_iff_mem] at used ⊢
    obtain ⟨c,located,hit⟩ := List.mem_flatMap.mp used
    exact List.mem_flatMap.mpr ⟨c,List.mem_reverse.mpr located,hit⟩
  have vars : localQuery.2.2.length = q.2.2.length := by simp [localQuery,subQuery,block,cells]
  have gap := connectedImage_deficit f
  change q.2.1.toFinset.card + 2 ≤ 2 * q.2.2.length at gap
  have zero : PairSaturation.gate localQuery ≠ true := by
    intro atBoundary
    have exactSize := ((PairSaturation.gate_exact _).mp atBoundary).1
    rw [Fintype.card_fin,rows,vars] at exactSize
    omega
  have one : PairSaturation.oneGate localQuery ≠ true := by
    intro atBoundary
    have exactSize := ((PairSaturation.oneGate_exact _).mp atBoundary).1
    rw [rows,vars] at exactSize
    omega
  change DeficitComponents.run q = none
  rw [DeficitComponents.run,ite_eq_left cover,connectedImage_split f,List.map_cons,List.map_nil]
  change DeficitComponents.settle [localSolve localQuery] = none
  rw [localSolve,ite_eq_right zero,PairSaturation.decideOne,ite_eq_right one]
  rfl

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier.Connected
