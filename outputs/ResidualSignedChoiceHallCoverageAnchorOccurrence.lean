import ResidualSignedChoiceHallCoverageAnchorScan
import ResidualSignedChoiceHallOccurrenceComponentBarrier

/-! The automatic anchor test identifies precisely the cycle rows of the raw reduction. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL
open OccurrenceBarrier (Copy fromThreeSAT query varAt varAt_scope query_options mem_rowSlots rowSlots cycles)
open PairSaturation (options)

set_option maxHeartbeats 1800000

private theorem offered_card {f : CNF Nat} {k : Nat} (bound : k < f.toThreeOccurrence.length) :
    (offered (fromThreeSAT f) k).length = f.toThreeOccurrence[k].toFinset.card := by
  classical
  let g := f.toThreeOccurrence
  let q := query g
  let source := (offered q k).toFinset
  let target := g[k].toFinset
  have under (l : source) : l.val.1 < q.2.2.length := by
    obtain ⟨i,eq,_⟩ := offered_spec.mp (List.mem_toFinset.mp l.property)
    exact eq ▸ i.isLt
  let position (l : source) : Fin q.2.2.length := ⟨l.val.1,under l⟩
  let into (l : source) : target := by
    refine ⟨(varAt g (position l),l.val.2),List.mem_toFinset.mpr ?_⟩
    obtain ⟨i,eq,allowed⟩ := offered_spec.mp (List.mem_toFinset.mp l.property)
    have same : i = position l := Fin.ext eq
    have offered := query_options g i l.val.2 ▸ allowed
    obtain ⟨_,hit⟩ := mem_rowSlots.mp offered
    exact same ▸ hit
  have one : Function.Injective into := by
    intro x y eq
    have valued := congrArg (fun v : target => v.val) eq
    have keys := OccurrenceBarrier.varAt_injective g (congrArg Prod.fst valued)
    exact Subtype.ext (Prod.ext (congrArg Fin.val keys) (congrArg (fun p : Literal (Copy Nat) => p.2) valued))
  have onto : Function.Surjective into := by
    intro l
    obtain ⟨i,same,hit⟩ := OccurrenceComponentCount.lit_menu bound (List.mem_toFinset.mp l.property)
    let encoded : source := ⟨(i.val,l.val.2),List.mem_toFinset.mpr (offered_spec.mpr ⟨i,rfl,hit⟩)⟩
    exact ⟨encoded,Subtype.ext (Prod.ext same rfl)⟩
  have counts := Fintype.card_congr (Equiv.ofBijective into ⟨one,onto⟩)
  rw [Fintype.card_coe,Fintype.card_coe] at counts
  change (offered q k).length = target.card
  exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm.trans counts

private theorem source_row_width {f : CNF Nat} (width : ∀ c ∈ f,c.length = 3)
    {c : Clause (Copy Nat)} (used : c ∈ f.occurrenceClauses) : c.toFinset.card = 3 := by
  have sub : List.Sublist c f.occurrenceClauses.flatten := List.sublist_flatten_of_mem used
  have uniqueVar : (c.map Prod.fst).Nodup := (CNF.nodup_vars_occurrenceClauses f).sublist (sub.map Prod.fst)
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst uniqueVar)]
  obtain ⟨p,indexed,rfl⟩ := List.mem_map.mp used
  have fits := width p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed))
  simpa only [List.length_map,List.length_zipIdx] using fits

private theorem cycle_row_width {f : CNF Nat} {c : Clause (Copy Nat)} (used : c ∈ cycles f) : c.toFinset.card = 2 := by
  obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨x,_,y,_,rfl⟩ := OccurrenceBarrier.cycle_endpoints inside
  simp

private theorem at_prefix {f : CNF Nat} {j : Nat} (fits : j < f.toThreeOccurrence.length)
    (earlier : j < f.occurrenceClauses.length) : f.toThreeOccurrence[j] ∈ f.occurrenceClauses := by
  have h : (f.occurrenceClauses ++ cycles f)[j]? = some f.toThreeOccurrence[j] := List.getElem?_eq_getElem fits
  rw [List.getElem?_append_left earlier] at h
  exact List.mem_of_getElem? h

private theorem at_cycle {f : CNF Nat} {j : Nat} (fits : j < f.toThreeOccurrence.length)
    (later : f.occurrenceClauses.length ≤ j) : (cycles f)[j-f.occurrenceClauses.length]? = some f.toThreeOccurrence[j] := by
  have h : (f.occurrenceClauses ++ cycles f)[j]? = some f.toThreeOccurrence[j] := List.getElem?_eq_getElem fits
  rw [List.getElem?_append_right later] at h
  exact h

theorem anchor_keys_exact {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {k : Nat} :
    k ∈ (keys (table (fromThreeSAT f))).toFinset ↔ f.occurrenceClauses.length ≤ k ∧ k < f.toThreeOccurrence.length := by
  let q := fromThreeSAT f
  have keyLogic : k ∈ (keys (table q)).toFinset ↔ k < f.toThreeOccurrence.length ∧ (offered q k).length = 2 := by
    simp only [keys,binary,table,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq,List.mem_dedup]
    constructor
    · rintro ⟨p,⟨⟨j,fits,rfl⟩,two⟩,rfl⟩
      exact ⟨List.mem_range.mp fits,two⟩
    · rintro ⟨fits,two⟩
      exact ⟨(k,offered q k),⟨⟨k,List.mem_range.mpr fits,rfl⟩,two⟩,rfl⟩
  rw [keyLogic]
  constructor
  · rintro ⟨fits,two⟩
    refine ⟨?_,fits⟩
    by_contra prev
    have first := source_row_width three (at_prefix fits (Nat.lt_of_not_ge prev))
    rw [← offered_card fits,two] at first
    contradiction
  · rintro ⟨later,fits⟩
    exact ⟨fits,(offered_card fits).trans (cycle_row_width (List.mem_of_getElem? (at_cycle fits later)))⟩

private theorem signed_count (xs : List (Literal (Copy Nat))) (v : Copy Nat) :
    xs.count (v,false) + xs.count (v,true) = (xs.map Prod.fst).count v := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨x,b⟩ := p
    by_cases same : x = v
    · subst x
      cases b <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,ih]
    · cases b <;> simpa [List.count_cons,same,Ne.symm same,beq_iff_eq] using ih

private theorem cycle_sign_count {f : CNF Nat} {v : Copy Nat} (live : v ∈ f.toThreeOccurrence.distinctVars) (b : Bool) :
    (rowSlots (cycles f) (v,b)).toFinset.card ≤ 1 := by
  have present := (OccurrenceBarrier.split_copy_scope f).mp live
  have count := List.count_eq_one_of_mem (CNF.nodup_vars_occurrenceClauses f) present
  have three := CNF.count_vars_toThreeOccurrence f v
  change (f.occurrenceClauses ++ cycles f).vars.count v = 3 * f.occurrenceClauses.vars.count v at three
  rw [CNF.vars_append,List.count_append,count] at three
  have twice : ((cycles f).flatten.map Prod.fst).count v = 2 := by
    change (cycles f).vars.count v = 2
    omega
  have both (s : Bool) : 0 < (cycles f).flatten.count (v,s) := by
    obtain ⟨c,there,hit⟩ := OccurrenceBarrier.copy_offered f live s
    exact List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨c,there,hit⟩)
  have total := signed_count (cycles f).flatten v
  have one : (cycles f).flatten.count (v,b) ≤ 1 := by
    cases b
    · have positive := both true
      omega
    · have positive := both false
      omega
  exact (List.toFinset_card_le _).trans ((OccurrenceBarrier.rowSlots_length _ _).trans one)

theorem anchor_contact_exact {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    (i : Fin (fromThreeSAT f).2.2.length) (b : Bool) :
    (options (fromThreeSAT f) i b ∩ (keys (table (fromThreeSAT f))).toFinset).card = 1 := by
  let q := fromThreeSAT f
  let x := varAt f.toThreeOccurrence i
  let eligible := options q i b ∩ (keys (table q)).toFinset
  have live : x ∈ f.toThreeOccurrence.distinctVars := (varAt_scope _).mp ⟨i,rfl⟩
  let suffix := (rowSlots (cycles f) (x,b)).toFinset
  have moved : eligible.image (fun j => j - f.occurrenceClauses.length) = suffix := by
    ext k
    constructor
    · intro active
      obtain ⟨j,used,rfl⟩ := Finset.mem_image.mp active
      obtain ⟨atMenu,anchored⟩ := Finset.mem_inter.mp used
      obtain ⟨later,fits⟩ := (anchor_keys_exact three).mp anchored
      have inSlot : j ∈ (rowSlots f.toThreeOccurrence (x,b)).toFinset := query_options f.toThreeOccurrence i b ▸ atMenu
      obtain ⟨_,seen⟩ := mem_rowSlots.mp inSlot
      obtain ⟨valid,recover⟩ := List.getElem?_eq_some_iff.mp (at_cycle fits later)
      exact mem_rowSlots.mpr ⟨valid,recover.symm ▸ seen⟩
    · intro inSuffix
      obtain ⟨fits,seen⟩ := mem_rowSlots.mp inSuffix
      let j := k + f.occurrenceClauses.length
      have inFull : j < f.toThreeOccurrence.length := by
        change k + f.occurrenceClauses.length < (f.occurrenceClauses ++ cycles f).length
        simp only [List.length_append]
        omega
      have read : f.toThreeOccurrence[j] = (cycles f)[k] := (List.getElem_append_right' f.occurrenceClauses fits).symm
      have whole : j ∈ (rowSlots f.toThreeOccurrence (x,b)).toFinset := mem_rowSlots.mpr ⟨inFull,read.symm ▸ seen⟩
      have jKey := (anchor_keys_exact three).mpr ⟨Nat.le_add_left _ _,inFull⟩
      have inMenus : j ∈ options q i b := (query_options f.toThreeOccurrence i b).symm ▸ whole
      exact Finset.mem_image.mpr ⟨j,Finset.mem_inter.mpr ⟨inMenus,jKey⟩,by dsimp [j]; omega⟩
  have distinct : Set.InjOn (fun j => j - f.occurrenceClauses.length) eligible := by
    intro j used k also same
    have a := ((anchor_keys_exact three).mp (Finset.mem_inter.mp used).2).1
    have b := ((anchor_keys_exact three).mp (Finset.mem_inter.mp also).2).1
    change j - f.occurrenceClauses.length = k - f.occurrenceClauses.length at same
    omega
  have bound := cycle_sign_count live b
  have nonempty : 0 < suffix.card := by
    obtain ⟨c,there,hit⟩ := OccurrenceBarrier.copy_offered f live b
    obtain ⟨k,valid,same⟩ := List.mem_iff_getElem.mp there
    exact Finset.card_pos.mpr ⟨k,mem_rowSlots.mpr ⟨valid,same.symm ▸ hit⟩⟩
  have size : eligible.card = suffix.card := (Finset.card_image_of_injOn distinct).symm.trans (congrArg Finset.card moved)
  change eligible.card = 1
  rw [size]
  exact le_antisymm bound (Nat.succ_le_of_lt nonempty)

theorem raw_gate {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) : gate (fromThreeSAT f) (table (fromThreeSAT f)) = true := by
  let q := fromThreeSAT f
  apply (gate_exact q _).mpr
  refine ⟨?_,anchor_contact_exact three⟩
  have keysEq : (keys (table q)).toFinset = Finset.Ico f.occurrenceClauses.length f.toThreeOccurrence.length := by
    ext k
    exact (anchor_keys_exact three).trans Finset.mem_Ico.symm
  rw [keysEq,Nat.card_Ico,Fintype.card_fin,CNF.length_toThreeOccurrence]
  have firstLength : f.occurrenceClauses.length = f.length := by simp [CNF.occurrenceClauses]
  rw [firstLength,Nat.add_sub_cancel_left]
  change f.vars.length = (f.toThreeOccurrence.distinctVars.map (fun v => (rowSlots f.toThreeOccurrence (v,false),rowSlots f.toThreeOccurrence (v,true)))).length
  rw [List.length_map]
  have vars : f.toThreeOccurrence.distinctVars.toFinset = f.toThreeOccurrence.vars.toFinset := by ext k; simp [CNF.mem_distinctVars]
  rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),vars]
  exact (CNF.numVars_toThreeOccurrence f).symm

def parent (f : CNF Nat) (i : Nat) : Nat :=
  if h : i < (fromThreeSAT f).2.2.length then (varAt f.toThreeOccurrence ⟨i,h⟩).1 else 0

theorem parent_index (f : CNF Nat) (i : Fin (fromThreeSAT f).2.2.length) :
    parent f i.val = (varAt f.toThreeOccurrence i).1 := by
  rw [parent,dite_eq_left i.isLt]
  rfl

private theorem source_lit {f : CNF Nat} {k : Nat} (fits : k < f.toThreeOccurrence.length) {l : Literal Nat}
    (used : l ∈ offered (fromThreeSAT f) k) : ∃ i : Fin (fromThreeSAT f).2.2.length, i.val = l.1 ∧
      (varAt f.toThreeOccurrence i,l.2) ∈ f.toThreeOccurrence[k] := by
  obtain ⟨i,same,offers⟩ := offered_spec.mp used
  obtain ⟨_,hit⟩ := mem_rowSlots.mp (query_options f.toThreeOccurrence i l.2 ▸ offers)
  exact ⟨i,same,hit⟩

theorem edge_within_parent {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {e : ParityReach.Edge}
    (used : e ∈ edges (table (fromThreeSAT f))) : parent f e.1 = parent f e.2.1 ∧ e.2.2 = false := by
  let q := fromThreeSAT f
  obtain ⟨⟨k,row⟩,there,rfl⟩ := List.mem_map.mp used
  obtain ⟨record,short⟩ := List.mem_filter.mp there
  have keyed : k ∈ (keys (table q)).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) there)
  obtain ⟨later,fits⟩ := (anchor_keys_exact three).mp keyed
  have recordEq : row = offered q k := by
    obtain ⟨j,_,same⟩ := List.mem_map.mp record
    cases same
    rfl
  rcases row with _ | ⟨l,_ | ⟨r,rest⟩⟩
  · simp at short
  · simp at short
  have empty : rest = [] := List.length_eq_zero_iff.mp (by
    have limit := beq_iff_eq.mp short
    simp only [List.length_cons] at limit
    omega)
  subst rest
  obtain ⟨v,_,cycle⟩ := List.mem_flatMap.mp (List.mem_of_getElem? (at_cycle fits later))
  obtain ⟨x,fromX,y,fromY,asRow⟩ := OccurrenceBarrier.cycle_endpoints cycle
  have ownerX : x.1 = v := beq_iff_eq.mp (List.mem_filter.mp fromX).2
  have ownerY : y.1 = v := beq_iff_eq.mp (List.mem_filter.mp fromY).2
  have lIn : l ∈ offered q k := recordEq ▸ List.mem_cons_self
  have rIn : r ∈ offered q k := recordEq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨il,ilEq,hl⟩ := source_lit fits lIn
  obtain ⟨ir,irEq,hr⟩ := source_lit fits rIn
  rw [asRow] at hl hr
  have parentL : parent f l.1 = (varAt f.toThreeOccurrence il).1 := ilEq ▸ parent_index f il
  have parentR : parent f r.1 = (varAt f.toThreeOccurrence ir).1 := irEq ▸ parent_index f ir
  have distinct : l ≠ r := (List.nodup_cons.mp (recordEq.symm ▸ List.nodup_dedup _)).1 ∘ List.mem_singleton.mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl hr
  rcases hl with ⟨el,sl⟩ | ⟨el,sl⟩ <;> rcases hr with ⟨er,sr⟩ | ⟨er,sr⟩
  · have toSame : il = ir := OccurrenceBarrier.varAt_injective _ (el.trans er.symm)
    exact (distinct (Prod.ext (ilEq.symm.trans ((congrArg Fin.val toSame).trans irEq)) (sl.trans sr.symm))).elim
  · exact ⟨(parentL.trans (congrArg Prod.fst el)).trans (ownerX.trans
      (ownerY.symm.trans ((congrArg Prod.fst er).symm.trans parentR.symm))),by simp [toEdge,sl,sr]⟩
  · exact ⟨(parentL.trans (congrArg Prod.fst el)).trans (ownerY.trans
      (ownerX.symm.trans ((congrArg Prod.fst er).symm.trans parentR.symm))),by simp [toEdge,sl,sr]⟩
  · have toSame : il = ir := OccurrenceBarrier.varAt_injective _ (el.trans er.symm)
    exact (distinct (Prod.ext (ilEq.symm.trans ((congrArg Fin.val toSame).trans irEq)) (sl.trans sr.symm))).elim

private theorem reached_parent {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {u : Nat} {p : ParityReach.Mark}
    (path : ParityReach.Reach (edges (table (fromThreeSAT f))) [(u,false)] p) : parent f p.1 = parent f u ∧ p.2 = false := by
  induction path with
  | start used =>
    obtain rfl := List.mem_singleton.mp used
    exact ⟨rfl,rfl⟩
  | step old link ih =>
    rename_i a b
    rcases (ParityReach.adjacent_iff ..).mp link with left | right
    · obtain ⟨parentEq,parity⟩ := edge_within_parent three left
      exact ⟨parentEq.symm.trans ih.1,by simpa only [ih.2,Bool.false_xor] using parity⟩
    · obtain ⟨parentEq,parity⟩ := edge_within_parent three right
      exact ⟨parentEq.trans ih.1,by simpa only [ih.2,Bool.false_xor] using parity⟩

theorem representatives_preserve_parent {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (v : Nat) :
    let rows := table (fromThreeSAT f)
    parent f (HornPair.representative (formula rows) (edges rows) v) = parent f v ∧
      (HornPair.assignmentAt (formula rows) (edges rows) v).2 = false := by
  let rows := table (fromThreeSAT f)
  let base := formula rows
  let es := edges rows
  let ms := HornPair.relative es v
  have onlyFalse (w : Nat) : ms.contains (w,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have wrong := (reached_parent three (HornPair.relative_iff.mp (List.contains_iff_mem.mp hit))).2
    contradiction
  change parent f (HornPair.assignmentAt base es v).1 = parent f v ∧ (HornPair.assignmentAt base es v).2 = false
  unfold HornPair.assignmentAt
  change parent f ((HornPair.pick ms base.distinctVars).getD v) = parent f v ∧
    ms.contains ((HornPair.pick ms base.distinctVars).getD v,true) = false
  refine ⟨?_,onlyFalse _⟩
  cases found : HornPair.pick ms base.distinctVars with
  | none => rfl
  | some name =>
    have reachable : HornPair.covered ms name = true := List.find?_some (p := HornPair.covered ms) found
    have hit : (name,false) ∈ ms := by
      unfold HornPair.covered at reachable
      rw [onlyFalse name,Bool.or_false] at reachable
      exact List.contains_iff_mem.mp reachable
    exact (reached_parent three (HornPair.relative_iff.mp hit)).1

private theorem distinct_on_source_row {f : CNF Nat} {k : Nat} (fits : k < f.toThreeOccurrence.length)
    (distinct : (f.toThreeOccurrence[k].map (fun l => l.1.1)).Nodup) :
    ∀ l ∈ offered (fromThreeSAT f) k, ∀ r ∈ offered (fromThreeSAT f) k, parent f l.1 = parent f r.1 → l = r := by
  intro l hl r hr same
  obtain ⟨i,idx,left⟩ := source_lit fits hl
  obtain ⟨j,jdx,right⟩ := source_lit fits hr
  have a : parent f l.1 = (varAt f.toThreeOccurrence i).1 := idx ▸ parent_index f i
  have b : parent f r.1 = (varAt f.toThreeOccurrence j).1 := jdx ▸ parent_index f j
  obtain ⟨p,inP,atP⟩ := List.mem_iff_getElem.mp left
  obtain ⟨s,inS,atS⟩ := List.mem_iff_getElem.mp right
  let parents := f.toThreeOccurrence[k].map (fun l => l.1.1)
  have leftBound : p < parents.length := by simpa [parents] using inP
  have rightBound : s < parents.length := by simpa [parents] using inS
  have eq : parents[p]'leftBound = parents[s]'rightBound := by
    simpa only [parents,List.getElem_map,atP,atS] using a.symm.trans (same.trans b)
  have equal := (List.Nodup.getElem_inj_iff distinct).mp eq
  subst s
  have copyEq := atP.symm.trans atS
  have key := (OccurrenceBarrier.varAt_injective f.toThreeOccurrence) (congrArg Prod.fst copyEq)
  exact Prod.ext (idx.symm.trans ((congrArg Fin.val key).trans jdx)) (congrArg (fun p : Literal (Copy Nat) => p.2) copyEq)

theorem distinct_source_row_survives {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {k : Nat}
    (fits : k < f.toThreeOccurrence.length) (before : k < f.occurrenceClauses.length)
    (distinct : (f.toThreeOccurrence[k].map (fun l => l.1.1)).Nodup) :
    ∃ row ∈ prepared (table (fromThreeSAT f)), row.length = 3 := by
  let q := fromThreeSAT f
  let rows := table q
  let base := formula rows
  let raw := offered q k
  let es := edges rows
  let s := HornPair.assignmentAt base es
  let c := raw.map (SignedPropagationSubstitution.rename s)
  have sourceSeen : raw ∈ base := List.mem_map.mpr ⟨(k,raw),
    List.mem_map.mpr ⟨k,List.mem_dedup.mpr (List.mem_range.mpr fits),rfl⟩,rfl⟩
  have strict : ∀ l ∈ raw, ∀ r ∈ raw, (s l.1).1 = (s r.1).1 → l = r := by
    intro l here r there eq
    have left := (representatives_preserve_parent three l.1).1
    have right := (representatives_preserve_parent three r.1).1
    apply distinct_on_source_row fits distinct l here r there
    exact left.symm.trans ((congrArg (parent f) eq).trans right)
  have rawUnique : raw.Nodup := List.nodup_dedup _
  have cUnique : c.Nodup := rawUnique.map_on (fun l here r there eq => by
    have projection := congrArg (fun p : Literal Nat => p.1) eq
    exact strict l here r there projection)
  have noTaut : SignedPropagationSubstitution.tautology c ≠ true := by
    intro bad
    obtain ⟨a,listed,bends⟩ := List.any_eq_true.mp bad
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp listed
    obtain ⟨r,found,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp bends)
    have projection := congrArg (fun p : Literal Nat => p.1) eq
    have same := strict r found l used projection
    subst r
    have polarity := congrArg Prod.snd eq
    cases h : (SignedPropagationSubstitution.rename s l).2 <;> simp [PropagationRepair.opposite,h] at polarity
  have survived : c ∈ HornPair.quotientWith base es :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨raw,sourceSeen,rfl⟩,by
      rw [Bool.eq_false_iff.mpr noTaut]; rfl⟩
  refine ⟨c.dedup,List.mem_map_of_mem (f := List.dedup) survived,?_⟩
  rw [List.dedup_eq_self.mpr cUnique]
  change (raw.map (SignedPropagationSubstitution.rename s)).length = 3
  rw [List.length_map]
  exact (offered_card fits).trans (source_row_width three (at_prefix fits before))

theorem distinct_source_row_declines {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {k : Nat}
    (fits : k < f.toThreeOccurrence.length) (before : k < f.occurrenceClauses.length)
    (distinct : (f.toThreeOccurrence[k].map (fun l => l.1.1)).Nodup) : attempt (fromThreeSAT f) = none := by
  have checked := raw_gate three
  obtain ⟨c,present,size⟩ := distinct_source_row_survives three fits before distinct
  have wide : (prepared (table (fromThreeSAT f))).all (fun r => decide (r.length ≤ 2)) ≠ true := by
    intro all
    have bound := of_decide_eq_true (List.all_eq_true.mp all c present)
    omega
  rw [attempt,ite_eq_left checked,decidePrepared,ite_eq_right wide]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
