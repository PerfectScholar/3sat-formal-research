import ResidualNAEQuadraticCliqueSymmetricPairExceptionModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open RootDebit (symmetricBias)

set_option maxHeartbeats 1400000

abbrev State := List Key × List (List Key)

def remain (xs gone : List Key) : List Key :=
  xs.filter (fun p => !(gone.contains p))

theorem remain_mem {xs gone : List Key} {p : Key} : p ∈ remain xs gone ↔ p ∈ xs ∧ p ∉ gone := by
  simp [remain]

theorem block_partition {xs b : List Key} (nd : xs.Nodup) (sub : b ⊆ xs) (unique : b.Nodup) :
    (b++remain xs b).Perm xs := by
  let keep := xs.filter b.contains
  have eq : b.Perm keep := (List.perm_ext_iff_of_nodup unique (nd.filter _)).mpr (fun p => by
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩)
  exact (eq.append_right (remain xs b)).trans (List.filter_append_perm b.contains xs)

def harvest (es : List Coupling) (s : State) : State :=
  (obstruction es s.1).elim s (fun b => (remain s.1 b,b::s.2))

def run (es : List Coupling) (xs : List Key) : State :=
  (harvest es)^[xs.length] (xs,[])

structure Maintained (es : List Coupling) (initial : List Key) (s : State) : Prop where
  partition : (s.2.flatten++s.1).Perm initial
  sound : ∀ b ∈ s.2, Obstructs es b

private theorem maintained_step {es : List Coupling} {initial : List Key} {s : State}
    (nd : initial.Nodup) (old : Maintained es initial s) : Maintained es initial (harvest es s) := by
  cases h : obstruction es s.1 with
  | none => simpa only [harvest,h,Option.elim_none] using old
  | some b =>
    obtain ⟨sub,bad⟩ := obstruction_sound h
    have both := old.partition.nodup_iff.mpr nd
    have clean := (List.nodup_append'.mp both).2.1
    have part := block_partition clean sub bad.distinct
    simp only [harvest,h,Option.elim_some]
    constructor
    · change ((b++s.2.flatten)++remain s.1 b).Perm initial
      have swap : ((b++s.2.flatten)++remain s.1 b).Perm ((s.2.flatten++b)++remain s.1 b) :=
        List.perm_append_comm.append_right _
      have same : ((s.2.flatten++b)++remain s.1 b).Perm (s.2.flatten++s.1) := by
        simpa only [List.append_assoc] using part.append_left s.2.flatten
      exact swap.trans (same.trans old.partition)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | prior
      · exact bad
      · exact old.sound c prior

theorem run_maintained (es : List Coupling) (xs : List Key) (nd : xs.Nodup) :
    Maintained es xs (run es xs) := by
  have all (n : Nat) : Maintained es xs ((harvest es)^[n] (xs,[])) := by
    induction n with
    | zero => exact ⟨List.Perm.refl _,by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact maintained_step nd ih
  exact all _

private theorem harvest_shrinks {es : List Coupling} {xs b : List Key} (nd : xs.Nodup)
    (h : obstruction es xs = some b) : (remain xs b).length < xs.length := by
  obtain ⟨sub,bad⟩ := obstruction_sound h
  have a := (block_partition nd sub bad.distinct).length_eq
  have bpos : 0 < b.length := List.length_pos_iff.mpr bad.nonempty
  simp only [List.length_append] at a
  omega

theorem run_finished (es : List Coupling) (xs : List Key) (nd : xs.Nodup) :
    obstruction es (run es xs).1 = none := by
  have finish (n : Nat) (s : State) (ok : s.1.Nodup) (budget : s.1.length ≤ n) :
      obstruction es ((harvest es)^[n] s).1 = none := by
    induction n generalizing s with
    | zero =>
      change obstruction es s.1 = none
      cases h : obstruction es s.1 with
      | none => rfl
      | some b => exact (by have drop := harvest_shrinks ok h; omega : False).elim
    | succ n ih =>
      cases h : obstruction es s.1 with
      | none =>
        rw [Function.iterate_fixed (show harvest es s = s by simp [harvest,h])]
        exact h
      | some b =>
        rw [Function.iterate_succ_apply,show harvest es s = (remain s.1 b,b::s.2) by simp [harvest,h]]
        apply ih _ (ok.filter _)
        have drop := harvest_shrinks ok h
        change (remain s.1 b).length ≤ n
        omega
  exact finish xs.length (xs,[]) nd le_rfl

private theorem hitting_size {bs : List (List Key)} (apart : bs.Pairwise List.Disjoint)
    (ds : List Key) (hit : ∀ b ∈ bs, ∃ q ∈ b, q ∈ ds) : bs.length ≤ ds.length := by
  induction bs generalizing ds with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨x,hb,hd⟩ := hit b List.mem_cons_self
    have adj := List.pairwise_cons.mp apart
    have remaining : ∀ c ∈ bs, ∃ p ∈ c, p ∈ ds.erase x := by
      intro c hc
      obtain ⟨p,pc,pd⟩ := hit c (List.mem_cons_of_mem _ hc)
      have ne : p ≠ x := fun eq => List.disjoint_left.mp (adj.1 c hc) (eq.symm ▸ hb) pc
      exact ⟨p,pc,(List.mem_erase_of_ne ne).mpr pd⟩
    have rest := ih adj.2 (ds.erase x) remaining
    have size := (List.perm_cons_erase hd).length_eq
    simp only [List.length_cons] at size ⊢
    omega

theorem disjoint_obstruction_lower {es : List Coupling} {xs ds : List Key}
    {bs : List (List Key)} (pairwise : bs.Pairwise List.Disjoint)
    (valid : ∀ b ∈ bs, b ⊆ xs ∧ Obstructs es b)
    (good : Stable es (remain xs ds)) : bs.length ≤ ds.length := by
  apply hitting_size pairwise ds
  intro b hb
  obtain ⟨sub,bad⟩ := valid b hb
  by_contra no
  have kept : b ⊆ remain xs ds := by
    intro q hq
    refine remain_mem.mpr ⟨sub hq,?_⟩
    exact fun gone => no ⟨q,hq,gone⟩
  exact bad.persists _ kept good

theorem obstruction_packing_lower {es : List Coupling} {xs ds : List Key}
    (nd : xs.Nodup) (good : Stable es (remain xs ds)) : (run es xs).2.length ≤ ds.length := by
  have inv := run_maintained es xs nd
  have pairwise := (List.nodup_flatten.mp (List.nodup_append'.mp (inv.partition.nodup_iff.mpr nd)).1).2
  exact disjoint_obstruction_lower pairwise (fun b hb => ⟨fun q hq => inv.partition.subset
    (List.mem_append_left _ (List.mem_flatten.mpr ⟨b,hb,hq⟩)),inv.sound b hb⟩) good

theorem obstruction_packing_lower_of_fit {es : List Coupling} {xs ds : List Key} {m : Model}
    (nd : xs.Nodup) (sym : symmetricBias es xs = true)
    (fit : fits es (remain xs ds) m = true) : (run es xs).2.length ≤ ds.length :=
  obstruction_packing_lower nd (fits_stable (symmetric_sub sym List.filter_sublist.subset) fit)

theorem obstruction_packing_upper (es : List Coupling) (xs : List Key) (nd : xs.Nodup) :
    (run es xs).2.flatten.length ≤ 6*(run es xs).2.length := by
  have total (bs : List (List Key)) (h : ∀ b ∈ bs, Obstructs es b) :
      bs.flatten.length ≤ 6*bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have bSize := (h b List.mem_cons_self).size
      have tail := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega
  exact total _ (run_maintained es xs nd).sound

theorem run_rest_fits {es : List Coupling} {xs : List Key}
    (nd : xs.Nodup) (sym : symmetricBias es xs = true) :
    fits es (run es xs).1 (model es (run es xs).1) = true := by
  have inv := run_maintained es xs nd
  have sub : (run es xs).1 ⊆ xs := fun _ h => inv.partition.subset (List.mem_append_right _ h)
  have nd' := (List.nodup_append'.mp (inv.partition.nodup_iff.mpr nd)).2.1
  have sym' := symmetric_sub sym sub
  exact model_fits sym' nd' (no_obstruction_stable sym' (run_finished es xs nd))

theorem run_choices (es : List Coupling) (xs : List Key) (nd : xs.Nodup) :
    (remain xs (run es xs).2.flatten).Perm (run es xs).1 := by
  have inv := run_maintained es xs nd
  obtain ⟨_,clean,apart⟩ := List.nodup_append'.mp (inv.partition.nodup_iff.mpr nd)
  apply (List.perm_ext_iff_of_nodup (nd.filter _) clean).mpr
  intro p
  constructor
  · intro h
    obtain ⟨present,off⟩ := remain_mem.mp h
    exact (List.mem_append.mp (inv.partition.mem_iff.mpr present)).resolve_left off
  · intro h
    exact remain_mem.mpr ⟨inv.partition.subset (List.mem_append_right _ h),
      fun bad => List.disjoint_left.mp apart bad h⟩

#print axioms block_partition
#print axioms run_maintained
#print axioms run_finished
#print axioms disjoint_obstruction_lower
#print axioms obstruction_packing_lower_of_fit
#print axioms obstruction_packing_upper
#print axioms run_rest_fits
#print axioms run_choices

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
