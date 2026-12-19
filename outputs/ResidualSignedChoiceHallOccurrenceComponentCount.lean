import ResidualSignedChoiceHallTightOccurrence
import ResidualSignedChoiceHallRequiredBarrier

/-! Component counts inherited from separating literal occurrences and linking their copies. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount

open Cslib.Logic.PL
open OccurrenceBarrier (Copy fromThreeSAT query varAt varAt_scope query_options mem_rowSlots cycles)
open DeficitComponents (cells split tag subQuery)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components components_perm components_separated merge resources)
open PairSaturation (menu options)

set_option maxHeartbeats 1600000

private def cellAt (q : SignQuery) (i : Fin q.2.2.length) : Cell := tag (q.2.2[i.val],i.val)

private theorem cellAt_mem (q : SignQuery) (i : Fin q.2.2.length) : cellAt q i ∈ cells q :=
  List.mem_map.mpr ⟨_,List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩

private theorem cells_index {q : SignQuery} {c : Cell} (used : c ∈ cells q) : ∃ i, cellAt q i = c := by
  obtain ⟨p,existsAt,rfl⟩ := List.mem_map.mp used
  obtain ⟨fits,same⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp existsAt)
  exact ⟨⟨p.2,fits⟩,congrArg tag (Prod.ext same rfl)⟩

private theorem partition_mem {q : SignQuery} {c : Cell} {block : Family} (inBlock : c ∈ block) (found : block ∈ split q) :
    c ∈ cells q := (components_perm (cells q)).mem_iff.mp (List.mem_flatten.mpr ⟨block,found,inBlock⟩)

private theorem cellAt_option {q : SignQuery} {i : Fin q.2.2.length} {k : Nat} :
    Sum.inl k ∈ (cellAt q i).2.flatten ↔ ∃ b, k ∈ options q i b := by
  have reads : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
  simp only [cellAt,tag,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map]
  constructor
  · rintro ⟨v,found,same⟩
    have eq := Sum.inl.inj same
    subst v
    rcases List.mem_append.mp found with lo | hi
    · exact ⟨false,by change k ∈ (q.2.2.getD i.val ([],[])).1.toFinset; rw [reads]; exact List.mem_toFinset.mpr lo⟩
    · exact ⟨true,by change k ∈ (q.2.2.getD i.val ([],[])).2.toFinset; rw [reads]; exact List.mem_toFinset.mpr hi⟩
  · rintro ⟨b,hit⟩
    refine ⟨k,?_,rfl⟩
    cases b
    · change k ∈ (q.2.2.getD i.val ([],[])).1.toFinset at hit
      rw [reads] at hit
      exact List.mem_append_left _ (List.mem_toFinset.mp hit)
    · change k ∈ (q.2.2.getD i.val ([],[])).2.toFinset at hit
      rw [reads] at hit
      exact List.mem_append_right _ (List.mem_toFinset.mp hit)

private theorem separated {q : SignQuery} {a b : Family} (ha : a ∈ split q) (hb : b ∈ split q) (ne : a ≠ b) :
    List.Disjoint (resources a) (resources b) := by
  obtain ⟨i,ai,eqA⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,bj,eqB⟩ := List.mem_iff_getElem.mp hb
  have distinct : i ≠ j := fun same => by subst j; exact ne (eqA.symm.trans eqB)
  rcases lt_or_gt_of_ne distinct with ab | ba
  · simpa only [eqA,eqB] using (components_separated (cells q)).rel_getElem_of_lt ai bj ab
  · have reverse := (components_separated (cells q)).rel_getElem_of_lt bj ai ba
    rw [eqB,eqA] at reverse
    exact List.disjoint_comm.mp reverse

private theorem component_owns {q : SignQuery} {block : Family} {c : Cell}
    (blockSeen : block ∈ split q) (cSeen : c ∈ cells q) {k : Nat}
    (hosted : Sum.inl k ∈ resources block) (hit : Sum.inl k ∈ c.2.flatten) : c ∈ block := by
  obtain ⟨place,there,entered⟩ := List.mem_flatten.mp ((components_perm (cells q)).mem_iff.mpr cSeen)
  by_cases same : place = block
  · exact same ▸ entered
  · exact (List.disjoint_left.mp (separated blockSeen there (Ne.symm same)) hosted
      (List.mem_flatMap.mpr ⟨c,entered,hit⟩)).elim

private theorem block_nodup (q : SignQuery) {block : Family} (seen : block ∈ split q) : (DeficitComponents.names block).Nodup := by
  have all : (DeficitComponents.names (cells q)).Nodup := by
    simpa only [DeficitComponents.names,cells,List.map_map,Function.comp_def,tag] using List.nodup_zipIdx_map_snd q.2.2
  have entire : (DeficitComponents.names (split q).flatten).Nodup :=
    ((components_perm (cells q)).map (fun c : Cell => c.1.1)).nodup_iff.mpr all
  have smaller : List.Sublist block (split q).flatten := List.sublist_flatten_of_mem seen
  exact entire.sublist (smaller.map _)

private theorem block_nonempty (q : SignQuery) {block : Family} (seen : block ∈ split q) : block ≠ [] := by
  have keep (cs : Family) (blocks : List Family) (nonempty : ∀ b ∈ blocks, b ≠ []) :
      ∀ b ∈ cs.foldl merge blocks, b ≠ [] := by
    induction cs generalizing blocks with
    | nil => exact nonempty
    | cons c rest ih =>
      rw [List.foldl_cons]
      apply ih
      intro b used
      rcases List.mem_cons.mp used with rfl | late
      · exact List.cons_ne_nil _ _
      · exact nonempty b (List.mem_filter.mp late).1
  exact keep (cells q) [] (by simp) block seen

def indices (q : SignQuery) (block : Family) : Finset (Fin q.2.2.length) :=
  Finset.univ.filter (fun i => i.val ∈ DeficitComponents.names block)

private theorem mem_indices {q : SignQuery} {block : Family} {i : Fin q.2.2.length} (seen : block ∈ split q) :
    i ∈ indices q block ↔ cellAt q i ∈ block := by
  simp only [indices,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro tagged
    obtain ⟨c,present,key⟩ := List.mem_map.mp tagged
    obtain ⟨j,eq⟩ := cells_index (partition_mem present seen)
    have same : j = i := Fin.ext ((congrArg (fun cell : Cell => cell.1.1) eq).trans key)
    exact same ▸ (eq.symm ▸ present)
  · intro present
    exact List.mem_map_of_mem (f := fun c : Cell => c.1.1) present

def copies (f : CNF Nat) (block : Family) : Finset (Copy Nat) :=
  (indices (fromThreeSAT f) block).image (varAt f.toThreeOccurrence)

private theorem copy_count {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f)) :
    (copies f block).card = block.length := by
  let q := query f.toThreeOccurrence
  have vals : (indices q block).image Fin.val = (DeficitComponents.names block).toFinset := by
    ext k
    constructor
    · intro hit
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hit
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp mem).2
    · intro hit
      obtain ⟨c,present,same⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
      obtain ⟨i,eq⟩ := cells_index (partition_mem present seen)
      have idx : i.val = k := (congrArg (fun c : Cell => c.1.1) eq).trans same
      exact Finset.mem_image.mpr ⟨i,(mem_indices seen).mpr (eq.symm ▸ present),idx⟩
  calc
    (copies f block).card = (indices q block).card :=
      Finset.card_image_of_injective (indices q block) (OccurrenceBarrier.varAt_injective f.toThreeOccurrence)
    _ = ((indices q block).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (DeficitComponents.names block).toFinset.card := congrArg Finset.card vals
    _ = block.length := by rw [List.toFinset_card_of_nodup (block_nodup q seen)]; simp [DeficitComponents.names]

private theorem copy_in_prefix {f : CNF Nat} {block : Family} {v : Copy Nat} (used : v ∈ copies f block) :
    v ∈ f.occurrenceClauses.vars := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
  exact (OccurrenceBarrier.split_copy_scope f).mp ((varAt_scope _).mp ⟨i,rfl⟩)

def touchesCopy (X : Finset (Copy Nat)) (clause : Clause (Copy Nat)) : Bool :=
  clause.any (fun l => decide (l.1 ∈ X))

theorem lit_menu {f : CNF Nat} {j : Nat} (fits : j < f.toThreeOccurrence.length) {l : Literal (Copy Nat)}
    (here : l ∈ f.toThreeOccurrence[j]) : ∃ i : Fin (fromThreeSAT f).2.2.length,
      varAt f.toThreeOccurrence i = l.1 ∧ j ∈ options (fromThreeSAT f) i l.2 := by
  have used : l.1 ∈ f.toThreeOccurrence.distinctVars := by
    rw [CNF.mem_distinctVars]
    exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨_,List.getElem_mem fits,here⟩,rfl⟩
  obtain ⟨i,same⟩ := (varAt_scope f.toThreeOccurrence).mpr used
  have permitted : j ∈ (OccurrenceBarrier.rowSlots f.toThreeOccurrence (varAt f.toThreeOccurrence i,l.2)).toFinset :=
    mem_rowSlots.mpr ⟨fits,by rw [same]; exact here⟩
  exact ⟨i,same,(query_options f.toThreeOccurrence i l.2).symm ▸ permitted⟩

theorem block_touches_exact {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f)) {j : Nat} :
    Sum.inl j ∈ resources block ↔ ∃ fits : j < f.toThreeOccurrence.length, touchesCopy (copies f block) f.toThreeOccurrence[j] = true := by
  constructor
  · intro located
    obtain ⟨c,there,near⟩ := List.mem_flatMap.mp located
    obtain ⟨i,rfl⟩ := cells_index (partition_mem there seen)
    obtain ⟨b,hit⟩ := cellAt_option.mp near
    have exactHit : j ∈ (OccurrenceBarrier.rowSlots f.toThreeOccurrence (varAt f.toThreeOccurrence i,b)).toFinset :=
      query_options f.toThreeOccurrence i b ▸ hit
    obtain ⟨fits,used⟩ := mem_rowSlots.mp exactHit
    exact ⟨fits,List.any_eq_true.mpr ⟨_,used,decide_eq_true (Finset.mem_image.mpr ⟨i,(mem_indices seen).mpr there,rfl⟩)⟩⟩
  · rintro ⟨fits,near⟩
    obtain ⟨l,here,inSet⟩ := List.any_eq_true.mp near
    obtain ⟨i,has,eq⟩ := Finset.mem_image.mp (of_decide_eq_true inSet)
    have available : j ∈ (OccurrenceBarrier.rowSlots f.toThreeOccurrence (varAt f.toThreeOccurrence i,l.2)).toFinset :=
      mem_rowSlots.mpr ⟨fits,by rw [eq]; exact here⟩
    exact List.mem_flatMap.mpr ⟨cellAt (fromThreeSAT f) i,(mem_indices seen).mp has,
      cellAt_option.mpr ⟨l.2,(query_options f.toThreeOccurrence i l.2).symm ▸ available⟩⟩

theorem block_row_closed {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f))
    {clause : Clause (Copy Nat)} (inFormula : clause ∈ f.toThreeOccurrence)
    (near : touchesCopy (copies f block) clause = true) : ∀ l ∈ clause, l.1 ∈ copies f block := by
  obtain ⟨j,fits,eq⟩ := List.mem_iff_getElem.mp inFormula
  have hosted := (block_touches_exact seen).mpr ⟨fits,eq.symm ▸ near⟩
  intro l here
  obtain ⟨i,same,hit⟩ := lit_menu fits (eq.symm ▸ here)
  have owned := component_owns seen (cellAt_mem _ i) hosted (cellAt_option.mpr ⟨l.2,hit⟩)
  exact Finset.mem_image.mpr ⟨i,(mem_indices seen).mpr owned,same⟩

private def mentions (X : Finset (Copy Nat)) (g : CNF (Copy Nat)) : List (Copy Nat) :=
  g.vars.filter (fun v => decide (v ∈ X))

theorem incidence_count (X : Finset (Copy Nat)) (g : CNF (Copy Nat)) (width : Nat)
    (uniform : ∀ clause ∈ g, clause.length = width)
    (closed : ∀ clause ∈ g, touchesCopy X clause = true → ∀ l ∈ clause, l.1 ∈ X) :
    (mentions X g).length = width * (g.filter (touchesCopy X)).length := by
  induction g with
  | nil => simp [mentions,CNF.vars]
  | cons c f ih =>
    have later := ih (fun d used => uniform d (List.mem_cons_of_mem _ used))
      (fun d used => closed d (List.mem_cons_of_mem _ used))
    have lengths : c.length = width := uniform c List.mem_cons_self
    have push : mentions X (c :: f) = ((c.map Prod.fst).filter (fun v => decide (v ∈ X))) ++ mentions X f := by
      simp only [mentions,CNF.vars,List.flatten_cons,List.map_append,List.filter_append]
    by_cases hit : touchesCopy X c = true
    · have all : ((c.map Prod.fst).filter (fun v => decide (v ∈ X))) = c.map Prod.fst := by
        apply List.filter_eq_self.mpr
        intro k listed
        obtain ⟨l,there,rfl⟩ := List.mem_map.mp listed
        exact decide_eq_true (closed c List.mem_cons_self hit l there)
      simp only [push,all,List.length_append,List.length_map,later,lengths,List.filter_cons,hit,ite_true,
        List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · have none : ((c.map Prod.fst).filter (fun v => decide (v ∈ X))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k listed yes
        obtain ⟨l,there,rfl⟩ := List.mem_map.mp listed
        exact hit (List.any_eq_true.mpr ⟨l,there,yes⟩)
      simpa only [push,none,List.nil_append,List.filter_cons,Bool.eq_false_iff.mpr hit,Bool.false_eq_true,ite_false] using later

private theorem ring_perm (f : CNF Nat) : (cycles f).vars.Perm (f.occurrenceClauses.vars ++ f.occurrenceClauses.vars) := by
  classical
  apply List.perm_iff_count.mpr
  intro v
  have combined := CNF.count_vars_toThreeOccurrence f v
  change (f.occurrenceClauses ++ cycles f).vars.count v = _ at combined
  rw [CNF.vars_append,List.count_append] at combined
  simp only [List.count_append]
  omega

private theorem prefix_tally {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f)) :
    (mentions (copies f block) f.occurrenceClauses).length = block.length := by
  have filtered : (mentions (copies f block) f.occurrenceClauses).toFinset = copies f block := by
    ext k
    simp only [mentions,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun incl => ⟨copy_in_prefix incl,incl⟩⟩
  have unique : (mentions (copies f block) f.occurrenceClauses).Nodup :=
    (CNF.nodup_vars_occurrenceClauses f).filter _
  rw [← List.toFinset_card_of_nodup unique,filtered,copy_count seen]

private theorem ring_tally {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f)) :
    (mentions (copies f block) (cycles f)).length = 2 * block.length := by
  have same := ((ring_perm f).filter (fun v => decide (v ∈ copies f block))).length_eq
  simp only [List.filter_append,List.length_append] at same
  change (mentions (copies f block) (cycles f)).length =
    (mentions (copies f block) f.occurrenceClauses).length + (mentions (copies f block) f.occurrenceClauses).length at same
  rw [prefix_tally seen] at same
  omega

private theorem toFinset_card_filtered_rows (g : CNF (Copy Nat)) (X : Finset (Copy Nat)) :
    (((g.zipIdx.filter (fun p => touchesCopy X p.1)).map Prod.snd).toFinset).card = (g.filter (touchesCopy X)).length := by
  have unique : ((g.zipIdx.filter (fun p => touchesCopy X p.1)).map Prod.snd).Nodup :=
    (List.nodup_zipIdx_map_snd g).sublist ((List.filter_sublist (l := g.zipIdx)).map Prod.snd)
  rw [List.toFinset_card_of_nodup unique,List.length_map]
  have ordered : ((g.zipIdx.filter (fun p => touchesCopy X p.1)).map Prod.fst) = g.filter (touchesCopy X) := by
    change ((g.zipIdx.filter (touchesCopy X ∘ Prod.fst)).map Prod.fst) = _
    rw [← List.filter_map,List.zipIdx_map_fst]
  exact (List.length_map _).symm.trans (congrArg List.length ordered)

private theorem block_slot_count {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f)) :
    (subQuery (fromThreeSAT f) block).2.1.toFinset.card = (f.toThreeOccurrence.filter (touchesCopy (copies f block))).length := by
  let g := f.toThreeOccurrence
  let req := (subQuery (fromThreeSAT f) block).2.1.toFinset
  have eq : req = ((g.zipIdx.filter (fun p => touchesCopy (copies f block) p.1)).map Prod.snd).toFinset := by
    ext k
    simp only [req,subQuery,DeficitComponents.keep,fromThreeSAT,query,List.mem_toFinset,List.mem_filter,
      List.contains_iff_mem,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨_,used⟩
      obtain ⟨fits,here⟩ := (block_touches_exact seen).mp used
      exact ⟨(g[k],k),⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fits),here⟩,rfl⟩
    · rintro ⟨⟨c,i⟩,⟨indexed,touched⟩,rfl⟩
      obtain ⟨fits,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp indexed)
      exact ⟨fits,(block_touches_exact seen).mpr ⟨fits,read.symm ▸ touched⟩⟩
  change req.card = _
  rw [eq,toFinset_card_filtered_rows]

def sourceRows (f : CNF Nat) (block : Family) : Nat := (f.occurrenceClauses.filter (touchesCopy (copies f block))).length

def cycleRows (f : CNF Nat) (block : Family) : Nat := ((cycles f).filter (touchesCopy (copies f block))).length

theorem block_exact_counts {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f))
    (three : ∀ c ∈ f,c.length = 3) :
    block.length = 3 * sourceRows f block ∧ cycleRows f block = 3 * sourceRows f block ∧
    (subQuery (fromThreeSAT f) block).2.1.toFinset.card = 4 * sourceRows f block ∧ 0 < sourceRows f block := by
  have widthOrig : ∀ c ∈ f.occurrenceClauses,c.length = 3 := by
    intro c found
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp found
    have original := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp seen)
    simpa only [List.length_map,List.length_zipIdx] using three p.1 original
  have widthRing : ∀ c ∈ cycles f,c.length = 2 := by
    intro c found
    obtain ⟨v,_,has⟩ := List.mem_flatMap.mp found
    exact CNF.length_of_mem_implicationCycle _ has
  have slotsOrig := incidence_count (copies f block) f.occurrenceClauses 3 widthOrig
    (fun c h => block_row_closed seen (List.mem_append_left _ h))
  have slotsRing := incidence_count (copies f block) (cycles f) 2 widthRing
    (fun c h => block_row_closed seen (List.mem_append_right _ h))
  rw [prefix_tally seen] at slotsOrig
  rw [ring_tally seen] at slotsRing
  have sum := block_slot_count seen
  change _ = ((f.occurrenceClauses ++ cycles f).filter (touchesCopy (copies f block))).length at sum
  rw [List.filter_append,List.length_append] at sum
  have positive := List.length_pos_iff.mpr (block_nonempty _ seen)
  change block.length = 3 * sourceRows f block at slotsOrig
  change 2 * block.length = 2 * cycleRows f block at slotsRing
  change _ = sourceRows f block + cycleRows f block at sum
  omega

theorem block_deficit {f : CNF Nat} {block : Family} (seen : block ∈ split (fromThreeSAT f))
    (three : ∀ c ∈ f,c.length = 3) :
    (subQuery (fromThreeSAT f) block).2.1.toFinset.card + 2 ≤ 2 * (subQuery (fromThreeSAT f) block).2.2.length := by
  obtain ⟨vars,_,demands,positive⟩ := block_exact_counts seen three
  have size : (subQuery (fromThreeSAT f) block).2.2.length = block.length := by simp [subQuery]
  omega

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount
