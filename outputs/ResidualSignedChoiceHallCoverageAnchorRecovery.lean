import ResidualSignedChoiceHallCoverageAnchorOccurrence

/-! The cycle equations identify exactly the copies of each source variable. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL
open OccurrenceBarrier (Copy fromThreeSAT varAt varAt_scope cycles)

set_option maxHeartbeats 2000000

private abbrev records (f : CNF Nat) := table (fromThreeSAT f)
private abbrev base (f : CNF Nat) := formula (records f)
private abbrev relations (f : CNF Nat) := edges (records f)
private abbrev quotientName (f : CNF Nat) := HornPair.representative (base f) (relations f)

private def copyIndex (f : CNF Nat) (x : Copy Nat) : Nat := f.toThreeOccurrence.distinctVars.idxOf x

private theorem copyIndex_at (f : CNF Nat) (i : Fin (fromThreeSAT f).2.2.length) :
    copyIndex f (varAt f.toThreeOccurrence i) = i.val := by
  unfold copyIndex OccurrenceBarrier.varAt
  exact (CNF.nodup_distinctVars f.toThreeOccurrence).idxOf_getElem i.val _

private theorem offered_at {f : CNF Nat} {k : Nat} (valid : k < f.toThreeOccurrence.length)
    {x : Copy Nat} {b : Bool} (used : (x,b) ∈ f.toThreeOccurrence[k]) :
    (copyIndex f x,b) ∈ offered (fromThreeSAT f) k := by
  obtain ⟨i,eq,allowed⟩ := OccurrenceComponentCount.lit_menu valid used
  refine offered_spec.mpr ⟨i,?_,allowed⟩
  change varAt f.toThreeOccurrence i = x at eq
  change i.val = copyIndex f x
  rw [← eq,copyIndex_at]

private theorem encoded_record {f : CNF Nat} {k : Nat} (valid : k < f.toThreeOccurrence.length) :
    (k,offered (fromThreeSAT f) k) ∈ records f :=
  List.mem_map.mpr ⟨k,List.mem_dedup.mpr (List.mem_range.mpr valid),rfl⟩

private theorem cycle_members_same {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {x y : Copy Nat} (row : [(x,false),(y,true)] ∈ cycles f) :
    quotientName f (copyIndex f x) = quotientName f (copyIndex f y) := by
  obtain ⟨j,jFits,rowIs⟩ := List.mem_iff_getElem.mp row
  let k := j + f.occurrenceClauses.length
  have valid : k < f.toThreeOccurrence.length := by
    change j + f.occurrenceClauses.length < (f.occurrenceClauses ++ cycles f).length
    simp only [List.length_append]
    omega
  have atK : f.toThreeOccurrence[k] = [(x,false),(y,true)] :=
    (List.getElem_append_right' f.occurrenceClauses jFits).symm.trans rowIs
  let l : Literal Nat := (copyIndex f x,false)
  let r : Literal Nat := (copyIndex f y,true)
  let clause := offered (fromThreeSAT f) k
  have left : l ∈ clause := offered_at valid (by rw [atK]; exact List.mem_cons_self)
  have right : r ∈ clause := offered_at valid (by rw [atK]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have anchor : k ∈ (keys (records f)).toFinset :=
    (anchor_keys_exact three).mpr ⟨Nat.le_add_left _ _,valid⟩
  obtain ⟨p,pFound,pKey⟩ := List.mem_map.mp (List.mem_toFinset.mp anchor)
  have kept := List.mem_filter.mp pFound
  obtain ⟨i,_,pIs⟩ := List.mem_map.mp kept.1
  have eqKey : i = k := (congrArg Prod.fst pIs).trans pKey
  subst i
  have pEq : p = (k,clause) := pIs.symm
  have short : clause.length = 2 := by simpa only [pEq,beq_iff_eq] using kept.2
  have distinct : l ≠ r := by intro same; exact Bool.noConfusion (congrArg Prod.snd same)
  have asPair : clause = [l,r] ∨ clause = [r,l] := by
    rcases shape : clause with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · simp [shape] at short
    · simp [shape] at short
    have nil : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [shape,List.length_cons] at short
      omega)
    subst rest
    have useL : l = a ∨ l = b := by simpa [shape] using left
    have useR : r = a ∨ r = b := by simpa [shape] using right
    rcases useL with h | h <;> rcases useR with g | g
    · exact (distinct (h.trans g.symm)).elim
    · exact Or.inl (by rw [h,g])
    · exact Or.inr (by rw [h,g])
    · exact (distinct (h.trans g.symm)).elim
  have asEdge : toEdge clause ∈ relations f := List.mem_map.mpr ⟨p,pFound,by rw [pEq]⟩
  have inBase : clause ∈ base f := List.mem_map_of_mem (f := Prod.snd) (encoded_record valid)
  have lUsed : l.1 ∈ (base f).vars := CNF.mem_vars.mpr ⟨clause,inBase,l.2,left⟩
  have rUsed : r.1 ∈ (base f).vars := CNF.mem_vars.mpr ⟨clause,inBase,r.2,right⟩
  rcases asPair with forward | backward
  · rw [forward] at asEdge
    exact HornPair.same_representative asEdge lUsed
  · rw [backward] at asEdge
    exact (HornPair.same_representative asEdge rUsed).symm

private theorem find_source {f : CNF Nat} {x : Copy Nat} (live : x ∈ f.toThreeOccurrence.distinctVars) :
    x ∈ f.occurrenceCopies x.1 ∧ x.1 ∈ f.distinctVars := by
  have earlier := (OccurrenceBarrier.split_copy_scope f).mp live
  refine ⟨List.mem_filter.mpr ⟨earlier,beq_self_eq_true _⟩,CNF.mem_distinctVars.mpr ?_⟩
  rw [← CNF.map_fst_vars_occurrenceClauses]
  exact List.mem_map_of_mem (f := Prod.fst) earlier

theorem representative_eq_of_parent {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    (i j : Fin (fromThreeSAT f).2.2.length) (same : parent f i.val = parent f j.val) :
    quotientName f i.val = quotientName f j.val := by
  let x := varAt f.toThreeOccurrence i
  let y := varAt f.toThreeOccurrence j
  have xy : x.1 = y.1 := (parent_index f i).symm.trans (same.trans (parent_index f j))
  obtain ⟨foundX,own⟩ := find_source ((varAt_scope _).mp ⟨i,rfl⟩)
  obtain ⟨foundY,_⟩ := find_source ((varAt_scope _).mp ⟨j,rfl⟩)
  let mark (z : Copy Nat) := decide (quotientName f (copyIndex f z) = quotientName f i.val)
  have stable : (CNF.implicationCycle (f.occurrenceCopies x.1)).eval mark = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨u,_,v,_,asRow⟩ := OccurrenceBarrier.cycle_endpoints used
    have inCycles : [(u,false),(v,true)] ∈ cycles f :=
      List.mem_flatMap.mpr ⟨x.1,own,asRow ▸ used⟩
    have eq := cycle_members_same three inCycles
    have values : mark u = mark v := by simp only [mark,eq]
    rw [asRow]
    cases first : mark u <;> simp [first,← values]
  have inSame : y ∈ f.occurrenceCopies x.1 := xy.symm ▸ foundY
  have equal := (CNF.eval_implicationCycle mark _).mp stable x foundX y inSame
  have accepts : mark y = true := by
    rw [← equal]
    simp [mark,x,copyIndex_at]
  have eq := of_decide_eq_true accepts
  rw [show copyIndex f y = j.val from copyIndex_at f j] at eq
  exact eq.symm

theorem representative_iff_parent {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    (i j : Fin (fromThreeSAT f).2.2.length) :
    quotientName f i.val = quotientName f j.val ↔ parent f i.val = parent f j.val := by
  constructor
  · intro same
    exact (representatives_preserve_parent three i.val).1.symm.trans
      ((congrArg (parent f) same).trans (representatives_preserve_parent three j.val).1)
  · exact representative_eq_of_parent three i j

private abbrev substitute (f : CNF Nat) := HornPair.assignmentAt (base f) (relations f)

private def contract (f : CNF Nat) (k : Nat) : Clause Nat :=
  (offered (fromThreeSAT f) k).map (SignedPropagationSubstitution.rename (substitute f))

private def decode (f : CNF Nat) (l : Literal Nat) : Literal Nat := (parent f l.1,l.2)

private theorem decode_rename {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (l : Literal Nat) :
    decode f (SignedPropagationSubstitution.rename (substitute f) l) = decode f l := by
  obtain ⟨source,sign⟩ := representatives_preserve_parent three l.1
  refine Prod.ext source ?_
  change SignedPropagationSubstitution.signedValue l.2 (substitute f l.1).2 = l.2
  simp [SignedPropagationSubstitution.signedValue,sign]

private theorem contract_name {f : CNF Nat} {k : Nat} {l : Literal Nat} (used : l ∈ contract f k) :
    ∃ i : Fin (fromThreeSAT f).2.2.length, l.1 = quotientName f i.val := by
  obtain ⟨p,inOffer,eq⟩ := List.mem_map.mp used
  obtain ⟨i,idx,_⟩ := offered_spec.mp inOffer
  refine ⟨i,?_⟩
  change l.1 = (substitute f i.val).1
  rw [← eq,idx]
  rfl

private theorem contract_parent_injective {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {k j : Nat} {l r : Literal Nat} (left : l ∈ contract f k) (right : r ∈ contract f j)
    (equal : parent f l.1 = parent f r.1) : l.1 = r.1 := by
  obtain ⟨i,lIs⟩ := contract_name left
  obtain ⟨u,rIs⟩ := contract_name right
  have lp := (representatives_preserve_parent three i.val).1
  have rp := (representatives_preserve_parent three u.val).1
  rw [lIs,rIs] at equal ⊢
  exact representative_eq_of_parent three i u (lp.symm.trans (equal.trans rp))

private theorem decode_members {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {k : Nat} (valid : k < f.toThreeOccurrence.length) (l : Literal Nat) :
    l ∈ (contract f k).map (decode f) ↔ l ∈ f.toThreeOccurrence[k].relabel Prod.fst := by
  simp only [contract,List.map_map,Function.comp_def,decode_rename three,Clause.relabel,List.mem_map]
  constructor
  · rintro ⟨p,used,rfl⟩
    obtain ⟨i,idx,edge⟩ := offered_spec.mp used
    have slot := OccurrenceBarrier.query_options f.toThreeOccurrence i p.2 ▸ edge
    obtain ⟨_,literal⟩ := OccurrenceBarrier.mem_rowSlots.mp slot
    refine ⟨(varAt f.toThreeOccurrence i,p.2),literal,?_⟩
    exact Prod.ext ((parent_index f i).symm.trans (congrArg (parent f) idx)) rfl
  · rintro ⟨p,used,rfl⟩
    obtain ⟨i,core,hit⟩ := OccurrenceComponentCount.lit_menu valid used
    refine ⟨(i.val,p.2),offered_spec.mpr ⟨i,rfl,hit⟩,?_⟩
    exact Prod.ext ((parent_index f i).trans (congrArg Prod.fst core)) rfl

private theorem tautology_iff_pairs (c : Clause Nat) :
    SignedPropagationSubstitution.tautology c = true ↔ ∃ l ∈ c, PropagationRepair.opposite l ∈ c := by
  simp [SignedPropagationSubstitution.tautology,List.any_eq_true]

private theorem decode_tautology {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (k : Nat) :
    SignedPropagationSubstitution.tautology ((contract f k).map (decode f)) =
      SignedPropagationSubstitution.tautology (contract f k) := by
  rw [Bool.eq_iff_iff,tautology_iff_pairs,tautology_iff_pairs]
  constructor
  · rintro ⟨_,inList,reversed⟩
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp inList
    obtain ⟨r,also,opp⟩ := List.mem_map.mp reversed
    have names := contract_parent_injective three also used (congrArg Prod.fst opp)
    have sign := congrArg (fun v : Literal Nat => v.2) opp
    exact ⟨l,used,(show r = PropagationRepair.opposite l from Prod.ext names sign) ▸ also⟩
  · rintro ⟨l,used,reversed⟩
    exact ⟨decode f l,List.mem_map_of_mem used,List.mem_map_of_mem reversed⟩

private theorem same_members_taut {l r : Clause Nat} (agrees : ∀ x, x ∈ l ↔ x ∈ r) :
    SignedPropagationSubstitution.tautology l = SignedPropagationSubstitution.tautology r := by
  rw [Bool.eq_iff_iff,tautology_iff_pairs,tautology_iff_pairs]
  exact ⟨fun ⟨x,inL,opp⟩ => ⟨x,(agrees x).mp inL,(agrees _).mp opp⟩,
    fun ⟨x,inR,opp⟩ => ⟨x,(agrees x).mpr inR,(agrees _).mpr opp⟩⟩

private theorem cycle_removed {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {k : Nat} (later : f.occurrenceClauses.length ≤ k) (valid : k < f.toThreeOccurrence.length) :
    SignedPropagationSubstitution.tautology (contract f k) = true := by
  have read : (f.occurrenceClauses ++ cycles f)[k]? = some f.toThreeOccurrence[k] := List.getElem?_eq_getElem valid
  rw [List.getElem?_append_right later] at read
  obtain ⟨v,_,inCycle⟩ := List.mem_flatMap.mp (List.mem_of_getElem? read)
  obtain ⟨x,hx,y,hy,asRow⟩ := OccurrenceBarrier.cycle_endpoints inCycle
  have equalParent : x.1 = y.1 :=
    (beq_iff_eq.mp (List.mem_filter.mp hx).2).trans (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm
  rw [← decode_tautology three k,same_members_taut (decode_members three valid),asRow]
  simp [Clause.relabel,equalParent,SignedPropagationSubstitution.tautology,PropagationRepair.opposite]

private theorem source_at {f : CNF Nat} {k : Nat} (within : k < f.occurrenceClauses.length)
    (valid : k < f.toThreeOccurrence.length) :
    ∃ inSource : k < f.length, f.toThreeOccurrence[k].relabel Prod.fst = f[k] := by
  have lookup : (f.occurrenceClauses ++ cycles f)[k]? = some f.toThreeOccurrence[k] := List.getElem?_eq_getElem valid
  rw [List.getElem?_append_left within] at lookup
  have forget := congrArg (fun g : CNF Nat => g[k]?) (CNF.relabel_occurrenceClauses f)
  change (f.occurrenceClauses.map (Clause.relabel Prod.fst))[k]? = f[k]? at forget
  rw [List.getElem?_map,lookup] at forget
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp forget.symm
  exact ⟨h,eq.symm⟩

private theorem base_row_iff {f : CNF Nat} (r : Clause Nat) :
    r ∈ base f ↔ ∃ k, k < f.toThreeOccurrence.length ∧ r = offered (fromThreeSAT f) k := by
  constructor
  · intro seen
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨k,needed,rfl⟩ := List.mem_map.mp used
    exact ⟨k,List.mem_range.mp (List.mem_dedup.mp needed),rfl⟩
  · rintro ⟨k,valid,rfl⟩
    exact List.mem_map_of_mem (f := Prod.snd) (encoded_record valid)

private theorem prepared_row_iff {f : CNF Nat} (r : Clause Nat) : r ∈ prepared (records f) ↔
    ∃ k, k < f.toThreeOccurrence.length ∧ SignedPropagationSubstitution.tautology (contract f k) = false ∧
      r = (contract f k).dedup := by
  simp only [prepared,HornPair.clean,HornPair.quotientWith,SignedPropagationSubstitution.rewrite,List.mem_map,
    List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨_,⟨⟨old,used,rfl⟩,taut⟩,rfl⟩
    obtain ⟨k,bound,rfl⟩ := (base_row_iff old).mp used
    exact ⟨k,bound,taut,rfl⟩
  · rintro ⟨k,bound,taut,rfl⟩
    exact ⟨contract f k,⟨⟨_,(base_row_iff _).mpr ⟨k,bound,rfl⟩,rfl⟩,taut⟩,rfl⟩

theorem quotient_parent_injective {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) :
    Set.InjOn (parent f) {v | v ∈ (prepared (records f)).vars} := by
  intro v hv w hw eq
  obtain ⟨r,used,p,has⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,also,q,hit⟩ := CNF.mem_vars.mp hw
  obtain ⟨k,_,_,rfl⟩ := (prepared_row_iff r).mp used
  obtain ⟨j,_,_,rfl⟩ := (prepared_row_iff s).mp also
  exact contract_parent_injective three (List.mem_dedup.mp has) (List.mem_dedup.mp hit) eq

def rowSets (f : CNF Nat) : Finset (Finset (Literal Nat)) := (f.map List.toFinset).toFinset

private theorem source_signature {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {k : Nat}
    (valid : k < f.toThreeOccurrence.length) (within : k < f.occurrenceClauses.length) :
    ∃ h : k < f.length,
      (Clause.relabel (parent f) (contract f k).dedup).toFinset = f[k].toFinset ∧
      SignedPropagationSubstitution.tautology (contract f k) = SignedPropagationSubstitution.tautology f[k] := by
  obtain ⟨h,same⟩ := source_at within valid
  refine ⟨h,?_,?_⟩
  · ext l
    simp only [List.mem_toFinset,Clause.relabel,List.mem_map,List.mem_dedup]
    have sign := decode_members three valid l
    rw [same] at sign
    have sameMap (a : Literal Nat) : Prod.map (parent f) id a = decode f a := by
      cases a
      rfl
    simpa only [List.mem_map,sameMap] using sign
  · rw [← decode_tautology three k,same_members_taut (decode_members three valid),same]

/-- The quotient clauses, in the order produced within each original row position. -/
def indexedQuotientRow (f : CNF Nat) (k : Nat) : Clause Nat := (contract f k).dedup

theorem quotient_row_has_index {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {r : Clause Nat} (used : r ∈ prepared (records f)) :
    ∃ k, ∃ h : k < f.length, r = indexedQuotientRow f k ∧
      (r.relabel (parent f)).toFinset = f[k].toFinset ∧
      SignedPropagationSubstitution.tautology f[k] = false := by
  obtain ⟨k,valid,kept,rfl⟩ := (prepared_row_iff r).mp used
  have within : k < f.occurrenceClauses.length := by
    by_contra outside
    rw [cycle_removed three (Nat.le_of_not_gt outside) valid] at kept
    contradiction
  obtain ⟨h,signature,taut⟩ := source_signature three valid within
  exact ⟨k,h,rfl,signature,taut.symm.trans kept⟩

/-- Column and clause ordering can change. Every normalized non-tautological source row survives
exactly as its signed set of distinct literals, and there are no auxiliary rows in the quotient. -/
theorem recovered_rows {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) :
    rowSets ((prepared (records f)).relabel (parent f)) =
      rowSets (f.filter (fun c => !SignedPropagationSubstitution.tautology c)) := by
  classical
  have length : f.occurrenceClauses.length = f.length := by simp [CNF.occurrenceClauses]
  ext S
  simp only [rowSets,List.mem_toFinset,List.mem_map,CNF.relabel,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨_,⟨r,used,rfl⟩,rfl⟩
    obtain ⟨k,valid,kept,rfl⟩ := (prepared_row_iff r).mp used
    have within : k < f.occurrenceClauses.length := by
      by_contra outside
      rw [cycle_removed three (Nat.le_of_not_gt outside) valid] at kept
      contradiction
    obtain ⟨h,signature,taut⟩ := source_signature three valid within
    exact ⟨f[k],⟨List.getElem_mem _,taut.symm.trans kept⟩,signature.symm⟩
  · rintro ⟨r,⟨used,kept⟩,rfl⟩
    obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp used
    have within : k < f.occurrenceClauses.length := length.symm ▸ h
    have valid : k < f.toThreeOccurrence.length := by
      change k < (f.occurrenceClauses ++ cycles f).length
      simp only [List.length_append]
      omega
    obtain ⟨_,signature,taut⟩ := source_signature three valid within
    exact ⟨_,⟨_,(prepared_row_iff _).mpr ⟨k,valid,taut.trans kept,rfl⟩,rfl⟩,signature⟩

/-- Recovery indexed by row position preserves identical source rows with their multiplicity. -/
theorem recovered_rows_counted {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) :
    (((prepared (records f)).relabel (parent f)).map List.toFinset).Perm
      ((f.filter (fun c => !SignedPropagationSubstitution.tautology c)).map List.toFinset) := by
  let read (k : Nat) := f[k]?.getD []
  let keep (k : Nat) := !SignedPropagationSubstitution.tautology (contract f k)
  let showRow (k : Nat) := (Clause.relabel (parent f) (indexedQuotientRow f k)).toFinset
  have originalLength : f.occurrenceClauses.length = f.length := by simp [CNF.occurrenceClauses]
  have inWhole (k : Nat) (h : k < f.length) : k < f.toThreeOccurrence.length := by
    change k < (f.occurrenceClauses ++ cycles f).length
    rw [List.length_append,originalLength]
    omega
  have atRead (k : Nat) (h : k < f.length) : read k = f[k] := by
    simp [read,List.getElem?_eq_getElem h]
  have signature {k : Nat} (h : k < f.length) :
      showRow k = (read k).toFinset ∧ keep k = !SignedPropagationSubstitution.tautology (read k) := by
    obtain ⟨within,decoded,taut⟩ := source_signature three (inWhole k h) (originalLength.symm ▸ h)
    rw [atRead k within]
    exact ⟨decoded,congrArg (! ·) taut⟩
  have range :
      ((List.range f.toThreeOccurrence.length).filter keep).Perm ((List.range f.length).filter keep) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).mpr
    intro k
    simp only [List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨valid,kept⟩
      have earlier : k < f.occurrenceClauses.length := by
        by_contra notEarlier
        simp [keep,cycle_removed three (Nat.le_of_not_gt notEarlier) valid] at kept
      exact ⟨originalLength ▸ earlier,kept⟩
    · exact fun ⟨h,kept⟩ => ⟨inWhole k h,kept⟩
  have rendered : (List.range f.length).map read = f := by
    apply List.ext_getElem (by simp)
    intro k _ h
    rw [List.getElem_map,List.getElem_range,atRead k h]
  have keysByIndex : (fromThreeSAT f).2.1 = List.range f.toThreeOccurrence.length := rfl
  have baseRows : base f = (List.range f.toThreeOccurrence.length).map (offered (fromThreeSAT f)) := by
    simp only [formula,table,keysByIndex,List.dedup_eq_self.mpr List.nodup_range,List.map_map,Function.comp_def]
  have rewritten : (base f).map (fun c => c.map (SignedPropagationSubstitution.rename (substitute f))) =
      (List.range f.toThreeOccurrence.length).map (contract f) := by
    conv_lhs => arg 2; rw [baseRows]
    simp only [List.map_map,Function.comp_def]
    rfl
  have counted :
      ((prepared (records f)).relabel (parent f)).map List.toFinset =
        ((List.range f.toThreeOccurrence.length).filter keep).map showRow := by
    simp only [prepared,HornPair.clean,HornPair.quotientWith,SignedPropagationSubstitution.rewrite,
      rewritten,CNF.relabel,List.filter_map,List.map_map,showRow,indexedQuotientRow,keep,Function.comp_def]
  have sameFilter :
      (List.range f.length).filter keep =
        (List.range f.length).filter (fun k => !SignedPropagationSubstitution.tautology (read k)) :=
    List.filter_congr (fun _ h => (signature (List.mem_range.mp h)).2)
  have sourceRows :
      ((List.range f.length).filter keep).map showRow =
        (f.filter (fun c => !SignedPropagationSubstitution.tautology c)).map List.toFinset := by
    calc
      _ = ((List.range f.length).filter keep).map (List.toFinset ∘ read) :=
        List.map_congr_left (fun _ h => (signature (List.mem_range.mp (List.mem_filter.mp h).1)).1)
      _ = _ := by
        rw [sameFilter,← List.map_map]
        change List.map List.toFinset (List.map read ((List.range f.length).filter
          ((fun c => !SignedPropagationSubstitution.tautology c) ∘ read))) = _
        rw [← List.filter_map,rendered]
  rw [counted,← sourceRows]
  exact range.map showRow

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
