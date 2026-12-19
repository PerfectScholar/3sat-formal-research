
import ResidualAffineDenialOrbitPeriodQuotientSolve

/-! Charge every compiled cell to an input occurrence, even when the
presentation of a homogeneous kernel changes during reclassification. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineClauseVolume (Covered)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private def tags (q : Query) : List (Table × Word) :=
  (OrderedOverlap.compileBanks q).flatMap fun t => t.2.map (t, ·)

private def charge (q : Query) (d : Equations) : Option (Table × Word) :=
  (Cells.compile (OrderedOverlap.group q (liveDenials q) d)).map fun t =>
    (t,wordOf t.1 (q.1 ++ d))

private theorem same_groups {q : Query} {a b : Equations} (same : TwoKernels.sameKernel q.1 a b) :
    OrderedOverlap.group q (liveDenials q) a = OrderedOverlap.group q (liveDenials q) b := by
  unfold OrderedOverlap.group
  congr 1
  apply List.filter_congr
  intro d _
  apply Bool.eq_iff_iff.mpr
  exact ⟨TwoKernels.sameKernel_trans (TwoKernels.sameKernel_symm same),
    TwoKernels.sameKernel_trans same⟩

theorem table_words {q : Query} {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q) :
    Good t := by
  obtain ⟨p,_,done⟩ := OrderedOverlap.compiled_from.mp ht
  obtain ⟨nd,_,sizes⟩ := Cells.compile_sparse done
  exact ⟨nd,sizes⟩

private theorem tags_nodup (q : Query) : (tags q).Nodup := by
  have classes : (OrderedOverlap.compileBanks q).Nodup := List.nodup_dedup _
  apply List.nodup_flatMap.mpr
  refine ⟨?_,classes.imp ?_⟩
  · intro t ht
    exact (table_words ht).1.map (fun _ _ h => congrArg Prod.snd h)
  · intro a b distinct cell ha hb
    obtain ⟨w,_,aw⟩ := List.mem_map.mp ha
    obtain ⟨v,_,bv⟩ := List.mem_map.mp hb
    exact distinct (congrArg Prod.fst (aw.trans bv.symm))

private theorem tags_charged (q : Query) : tags q ⊆ (liveDenials q).filterMap (charge q) := by
  intro cell hc
  obtain ⟨t,ht,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨word,inTable,rfl⟩ := List.mem_map.mp hw
  obtain ⟨p,_,DONE⟩ := OrderedOverlap.compiled_from.mp ht
  let g := OrderedOverlap.group q (liveDenials q) p
  have done : Cells.compile g = some t := DONE
  have tRows := (Cells.shape done).2.2
  rw [tRows] at inTable
  obtain ⟨d,head,hWord⟩ := List.mem_map.mp (List.mem_dedup.mp inTable)
  have source : d ∈ (liveDenials q).filter (fun row => Parallels.parallel (q.1 ++ p) (q.1 ++ row)) :=
    (live_mem.mp head).1
  obtain ⟨hd,related⟩ := List.mem_filter.mp source
  have equal := same_groups (q := q) related
  refine List.mem_filterMap.mpr ⟨d,hd,?_⟩
  unfold charge
  rw [← equal,done]
  exact congrArg some (Prod.ext rfl hWord)

theorem total_cells_le (q : Query) :
    ((OrderedOverlap.compileBanks q).map fun t => t.2.length).sum ≤ q.2.length := by
  classical
  have mono : (tags q).toFinset ⊆ ((liveDenials q).filterMap (charge q)).toFinset :=
    fun _ used => List.mem_toFinset.mpr (tags_charged q (List.mem_toFinset.mp used))
  have counted := Finset.card_le_card mono
  rw [List.toFinset_card_of_nodup (tags_nodup q)] at counted
  have sparse := List.toFinset_card_le (l := (liveDenials q).filterMap (charge q))
  have liveBound : (liveDenials q).length ≤ q.2.length := List.length_filter_le ..
  have bound := counted.trans (sparse.trans ((List.length_filterMap_le ..).trans liveBound))
  simpa [tags,List.length_flatMap] using bound

theorem tidy_eq {t : Table} (good : Good t) : tidy t = t := by
  unfold tidy
  rw [List.filter_eq_self.mpr (fun w hw => beq_iff_eq.mpr (good.2 w hw)),List.dedup_eq_self.mpr good.1]

theorem step_shape {t : Table} (good : Good t) :
    (step t).1.length ≤ t.1.length ∧ (step t).2.length ≤ t.2.length := by
  cases found : pick t with
  | none => simp [step,found]
  | some p =>
    have half := half_words good found
    simp only [step,found,Option.elim_some]
    exact ⟨(reduce_width_lt good found).le,by omega⟩

private theorem iter_shape {t : Table} (good : Good t) (i : Nat) :
    ((step^[i]) t).1.length ≤ t.1.length ∧ ((step^[i]) t).2.length ≤ t.2.length := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have now := step_shape (iterate_good good i)
    exact ⟨now.1.trans ih.1,now.2.trans ih.2⟩

theorem compress_shape {t : Table} (good : Good t) :
    (compress t).1.length ≤ t.1.length ∧ (compress t).2.length ≤ t.2.length := by
  simpa only [compress,tidy_eq good] using iter_shape good t.1.length

theorem compress_words_lt {t : Table} (good : Good t) {p : Choice} (hit : pick t = some p) :
    (compress t).2.length < t.2.length := by
  have nz : 0 < t.1.length := lt_of_le_of_lt (Nat.zero_le _) (pick_spec good hit).2.1
  have ws : 0 < t.2.length := by
    obtain ⟨pre,w,tail,form,_,_⟩ := List.findSome?_eq_some_iff.mp hit
    simp [form]
  have first := half_words good hit
  have remain := iter_shape (step_good good) (t.1.length-1)
  have ticks : t.1.length = (t.1.length-1)+1 := by omega
  unfold compress
  rw [tidy_eq good,ticks,Function.iterate_succ_apply]
  simp only [step,hit,Option.elim_some] at remain ⊢
  omega

private theorem sum_map_lt_of_hit {A : Type} (xs : List A) (f g : A → Nat)
    (order : ∀ x ∈ xs,f x ≤ g x) (strict : ∃ x ∈ xs,f x < g x) :
    (xs.map f).sum < (xs.map g).sum := by
  have leSum (ys : List A) (bounds : ∀ x ∈ ys, f x ≤ g x) :
      (ys.map f).sum ≤ (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (bounds _ List.mem_cons_self)
        (ih (fun z hz => bounds z (List.mem_cons_of_mem _ hz)))
  induction xs with
  | nil => simp at strict
  | cons x xs ih =>
    have tails := fun z hz => order z (List.mem_cons_of_mem _ hz)
    have head := order _ List.mem_cons_self
    obtain ⟨i,hi,small⟩ := strict
    rcases List.mem_cons.mp hi with rfl | later
    · simp only [List.map_cons,List.sum_cons]
      have h := leSum xs tails
      omega
    · simp only [List.map_cons,List.sum_cons]
      have h := ih tails ⟨i,later,small⟩
      omega

private theorem reduced_len (q : Query) :
    (reduced q).2.length = ((OrderedOverlap.compileBanks q).map fun t => (compress t).2.length).sum := by
  simp [reduced,render,List.length_flatMap]

theorem picked_reduces {q : Query} {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q)
    {p : Choice} (hit : pick t = some p) : (reduced q).2.length < q.2.length := by
  rw [reduced_len]
  exact (sum_map_lt_of_hit _ _ _
    (fun u hu => (compress_shape (table_words hu)).2)
      ⟨t,ht,compress_words_lt (table_words ht) hit⟩).trans_le (total_cells_le q)

theorem no_decrease_period_free {q : Query} (steady : ¬ (reduced q).2.length < q.2.length)
    {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q) (nonempty : t.2 ≠ []) {v : Word} :
    ¬ Period t.1.length t.2 v := by
  intro periodic
  have yes := pick_complete (table_words ht) nonempty periodic
  cases found : pick t with
  | none => simp [found] at yes
  | some p => exact steady (picked_reduces ht found)

theorem compiled_width {q : Query} {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q)
    {k : Nat} (upper : ∀ d ∈ q.2,d.length ≤ k) : t.1.length ≤ k := by
  obtain ⟨p,_,done⟩ := OrderedOverlap.compiled_from.mp ht
  let g := OrderedOverlap.group q (liveDenials q) p
  have h : Cells.compile g = some t := done
  rw [(Cells.shape h).1]
  unfold chart
  apply (AffineRelativeBasis.select_length ..).trans
  rw [zeroRows,List.length_map]
  cases seen : liveDenials g with
  | nil => simp
  | cons d ds =>
    have whereD : d ∈ liveDenials g := seen ▸ List.mem_cons_self
    have filterD : d ∈ (liveDenials q).filter (fun z => Parallels.parallel (q.1 ++ p) (q.1 ++ z)) :=
      (live_mem.mp whereD).1
    exact upper d (live_mem.mp (List.mem_filter.mp filterD).1).1

theorem reduced_width {q : Query} {k : Nat} (upper : ∀ d ∈ q.2, d.length ≤ k) :
    ∀ d ∈ (reduced q).2, d.length ≤ k := by
  intro d hd
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  rw [TwoKernels.pinned_length ((compress_good t).2 w hw)]
  exact (compress_shape (table_words ht)).1.trans (compiled_width ht upper)

private theorem reduce_scope {s : Finset Nat} {t : Table} {p : Choice}
    (good : Good t) (hit : pick t = some p) (available : Covered s t.1) : Covered s (reduce t p).1 := by
  intro e he v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have h : i < t.1.length := List.mem_range.mp (List.mem_filter.mp hi).1
  have k := (pick_spec good hit).2.1
  have source (j : Nat) (hj : j < t.1.length) : rowAt t.1 j ∈ t.1 := by
    have atRow : rowAt t.1 j = t.1[j] := by simp [rowAt,List.getD_eq_getElem?_getD,hj]
    rw [atRow]
    exact List.getElem_mem hj
  unfold cutRow at hv
  split at hv
  · exact (List.mem_append.mp hv).elim (available _ (source i h) v) (available _ (source p.2 k) v)
  · exact available _ (source i h) v hv

theorem compress_scope {s : Finset Nat} {t : Table} (available : Covered s t.1) :
    Covered s (compress t).1 := by
  have lift (i : Nat) : Covered s (((step^[i]) (tidy t)).1) := by
    induction i with
    | zero => exact available
    | succ i ih =>
      let current := (step^[i]) (tidy t)
      rw [Function.iterate_succ_apply']
      change Covered s (step current).1
      cases h : pick current with
      | none => simpa [step,h] using ih
      | some p =>
        simpa only [step,h,Option.elim_some] using reduce_scope (iterate_good (tidy_good t) i) h ih
  exact lift _

theorem pin_scope {s : Finset Nat} {key : Equations} (available : Covered s key) (w : Word) :
    Covered s (TwoKernels.pinned key w) := by
  intro e he v hv
  obtain ⟨⟨r,b⟩,used,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp used
  have index : i < key.length := by rw [List.length_zip] at hi; omega
  have rMem : r ∈ key := by
    have fstEq := congrArg Prod.fst eq
    rw [List.getElem_zip] at fstEq
    change key[i] = r at fstEq
    exact fstEq ▸ List.getElem_mem index
  exact available r rMem v hv

theorem reduced_scope {s : Finset Nat} {q : Query} (available : ∀ d ∈ q.2, Covered s d) :
    ∀ d ∈ (reduced q).2, Covered s d := by
  intro d hd
  obtain ⟨t,ht,sh⟩ := List.mem_flatMap.mp hd
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp sh
  exact pin_scope (compress_scope (OrderedOverlap.compiled_scope available ht)) w

#print axioms total_cells_le
#print axioms picked_reduces
#print axioms no_decrease_period_free
#print axioms reduced_width
#print axioms reduced_scope
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient
