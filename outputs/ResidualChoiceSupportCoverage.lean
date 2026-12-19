import ResidualChoiceMaximumRepairTargets

/-! Score a supplied matching by the union of the rows covered by its selected options. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair
open Finset

def shadows (q : Input) (t : Mark) : List Nat :=
  (q.1.1.zipIdx.filter (fun r => (r.2 != t.1) && attaches q r.1 t)).map Prod.snd

def support (q : Input) (t : Mark) : List Nat := t.1 :: shadows q t

def occurrences (q : Input) (targets : Targets OptionLabel) : List Nat :=
  targets.flatMap (support q)

def coverage (q : Input) (targets : Targets OptionLabel) : Nat :=
  (occurrences q targets).dedup.length

def additive (q : Input) (targets : Targets OptionLabel) : Nat := (occurrences q targets).length

def overlap (q : Input) (targets : Targets OptionLabel) : Nat :=
  additive q targets - coverage q targets

def certifies (q : Input) (targets : Targets OptionLabel) : Bool :=
  verifyMaximum q targets && (coverage q targets == q.1.1.length)

theorem verified_targets {q : Input} {targets : Targets OptionLabel}
    (checked : verifyMaximum q targets = true) : verifyTargets q targets = true := by
  have both : verifyTargets q targets = true ∧
      (measure q q.1.1.length == some (q.1.1.length - targets.length)) = true := by
    simpa only [verifyMaximum,Bool.and_eq_true] using checked
  exact both.1

private theorem zip_at {q : Input} {r : List Vertex × Nat} (listed : r ∈ q.1.1.zipIdx) :
    ∃ i : At q, i.val = r.2 ∧ q.1.1[i.val] = r.1 := by
  obtain ⟨inside,contents⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp listed)
  exact ⟨⟨r.2,inside⟩,rfl,contents⟩

private theorem same_index {q : Input} {r s : List Vertex × Nat}
    (ar : r ∈ q.1.1.zipIdx) (bs : s ∈ q.1.1.zipIdx) (same : r.2 = s.2) : r = s := by
  have first := List.mem_zipIdx_iff_getElem?.mp ar
  have second := List.mem_zipIdx_iff_getElem?.mp bs
  rw [same] at first
  exact Prod.ext (Option.some.inj (first.symm.trans second)) same

private theorem shadow_exact {q : Input} {t : Mark} {k : Nat} :
    k ∈ shadows q t ↔
      ∃ r ∈ q.1.1.zipIdx, k = r.2 ∧ r.2 ≠ t.1 ∧ attaches q r.1 t = true := by
  simp only [shadows,List.mem_map,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨r,⟨listed,off,ok⟩,atK⟩
    exact ⟨r,listed,atK.symm,off,ok⟩
  · rintro ⟨r,listed,atK,off,ok⟩
    exact ⟨r,⟨listed,off,ok⟩,atK.symm⟩

private theorem support_at {q : Input} (t : Mark) {r : List Vertex × Nat} (listed : r ∈ q.1.1.zipIdx) :
    r.2 ∈ support q t ↔ r.2 = t.1 ∨ attaches q r.1 t = true := by
  rw [support,List.mem_cons,shadow_exact]
  constructor
  · rintro (own | ⟨other,there,atRow,_,ok⟩)
    · exact Or.inl own
    · have same := same_index listed there atRow
      exact Or.inr (same.symm ▸ ok)
  · rintro (own | ok)
    · exact Or.inl own
    · by_cases own : r.2 = t.1
      · exact Or.inl own
      · exact Or.inr ⟨r,listed,rfl,own,ok⟩

private theorem gives_other_exception {q : Input} (shape : Shape q) {t : Mark}
    (offered : t ∈ marked q) {r : List Vertex × Nat} (listed : r ∈ q.1.1.zipIdx) (off : r.2 ≠ t.1)
    (ok : attaches q r.1 t = true) :
    ∃ x : OptionLabel, x.1 ∈ r.1 ∧ Exception q t.2.2 x.1 t.2.1 := by
  obtain ⟨i,atRow,contents⟩ := zip_at listed
  obtain ⟨inside,here⟩ := (marked_exact shape t).mp offered
  obtain ⟨x,hx,tests⟩ := List.any_eq_true.mp ok
  have flag : x.2 = t.2.2 ∧ blocked q x.1 t.2.1 = false := by
    simpa only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] using tests
  have xOffered := (menu_exact shape i x).mp (contents.symm ▸ hx)
  refine ⟨x,contents ▸ xOffered.1,⟨?_,flag.1 ▸ xOffered.2.1,here.2.1,?_⟩⟩
  · intro eq
    have same := MaximumRepair.vertex_row_unique shape xOffered.1 (eq.symm ▸ here.1)
    exact off (atRow.symm.trans (congrArg (fun j : At q => j.val) same))
  · exact fun adjacent => Bool.false_ne_true (flag.2.symm.trans (blocked_exact.mpr adjacent))

private theorem shadows_sublist (q : Input) (t : Mark) :
    List.Sublist (shadows q t) (q.1.1.zipIdx.map Prod.snd) :=
  List.filter_sublist.map _

theorem support_length_le_two {q : Input} (shape : Shape q) {t : Mark} (offered : t ∈ marked q) :
    (support q t).length ≤ 2 := by
  have nodup : (shadows q t).Nodup := (shadows_sublist q t).nodup (List.nodup_zipIdx_map_snd _)
  have small : (shadows q t).toFinset.card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro a b ha hb
    obtain ⟨r,seen,A,offR,yesR⟩ := shadow_exact.mp (List.mem_toFinset.mp ha)
    obtain ⟨s,found,B,offS,yesS⟩ := shadow_exact.mp (List.mem_toFinset.mp hb)
    obtain ⟨x,hx,ex⟩ := gives_other_exception shape offered seen offR yesR
    obtain ⟨y,hy,ey⟩ := gives_other_exception shape offered found offS yesS
    rcases shape.one_exception ex ey with same | bad
    · obtain ⟨i,ri,contentsR⟩ := zip_at seen
      obtain ⟨j,sj,contentsS⟩ := zip_at found
      have ij := MaximumRepair.vertex_row_unique shape (contentsR.symm ▸ hx)
        (contentsS.symm ▸ (same.1.symm ▸ hy))
      exact A.trans (ri.symm.trans ((congrArg (fun idx : At q => idx.val) ij).trans (sj.trans B.symm)))
    · exact (ex.1 bad.1).elim)
  rw [List.toFinset_card_of_nodup nodup] at small
  simpa [support] using Nat.succ_le_succ small

private theorem local_row_iff {q : Input} {targets : Targets OptionLabel} {r : List Vertex × Nat}
    (listed : r ∈ q.1.1.zipIdx) :
    (!(repairRow q targets r).isEmpty) = true ↔ r.2 ∈ occurrences q targets := by
  rw [occurrences,List.mem_flatMap]
  constructor
  · intro yes
    have nonempty : (repairRow q targets r).isEmpty = false := by
      simpa only [Bool.not_eq_true'] using yes
    unfold repairRow at nonempty
    split at nonempty
    · rename_i occupied
      obtain ⟨t,used,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp occupied)
      exact ⟨t,used,(support_at t listed).mpr (Or.inl same.symm)⟩
    · obtain ⟨y,hy⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nonempty
      obtain ⟨t,ht,_⟩ := List.mem_map.mp hy
      obtain ⟨used,safe⟩ := List.mem_filter.mp ht
      exact ⟨t,used,(support_at t listed).mpr (Or.inr safe)⟩
  · rintro ⟨t,used,covered⟩
    have nonempty : (repairRow q targets r).isEmpty = false := by
      unfold repairRow
      split
      · rfl
      · rename_i unoccupied
        have hit := (support_at t listed).mp covered
        have safe := hit.resolve_left (fun same =>
          unoccupied (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨t,used,same.symm⟩)))
        exact List.isEmpty_eq_false_iff_exists_mem.mpr
          ⟨code t.2.2,List.mem_map_of_mem (List.mem_filter.mpr ⟨used,safe⟩)⟩
    simpa only [Bool.not_eq_true'] using nonempty

theorem localCheck_iff_range_subset (q : Input) (targets : Targets OptionLabel) :
    localCheck q targets = true ↔ List.range q.1.1.length ⊆ occurrences q targets := by
  have indices : q.1.1.zipIdx.map Prod.snd = List.range q.1.1.length := by
    simp [List.zipIdx_map_snd,List.range_eq_range']
  rw [localCheck,List.all_eq_true,← indices]
  constructor
  · intro checked k member
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp member
    exact (local_row_iff listed).mp (checked _ (List.mem_map_of_mem listed))
  · intro covered row member
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp member
    exact (local_row_iff listed).mpr (covered (List.mem_map_of_mem listed))

private theorem support_bounded {q : Input} (shape : Shape q) {t : Mark} (offered : t ∈ marked q) :
    support q t ⊆ List.range q.1.1.length := by
  intro i used
  apply List.mem_range.mpr
  rcases List.mem_cons.mp used with own | other
  · exact own.symm ▸ ((marked_exact shape t).mp offered).choose
  · obtain ⟨r,seen,rfl,_,_⟩ := shadow_exact.mp other
    obtain ⟨j,rj,_⟩ := zip_at seen
    exact rj ▸ j.isLt

theorem occurrences_bounded {q : Input} (shape : Shape q) {targets : Targets OptionLabel}
    (valid : verifyTargets q targets = true) : occurrences q targets ⊆ List.range q.1.1.length := by
  intro i used
  obtain ⟨t,listed,seen⟩ := List.mem_flatMap.mp used
  exact support_bounded shape ((verifyTargets_exact.mp valid).2.2 t listed) seen

theorem coverage_le_rows {q : Input} (shape : Shape q) {targets : Targets OptionLabel}
    (valid : verifyTargets q targets = true) : coverage q targets ≤ q.1.1.length := by
  have sub : (occurrences q targets).toFinset ⊆ Finset.range q.1.1.length :=
    fun _ h => Finset.mem_range.mpr (List.mem_range.mp (occurrences_bounded shape valid (List.mem_toFinset.mp h)))
  simpa [coverage,List.card_toFinset] using Finset.card_le_card sub

theorem coverage_exact {q : Input} (shape : Shape q) {targets : Targets OptionLabel}
    (valid : verifyTargets q targets = true) :
    localCheck q targets = true ↔ coverage q targets = q.1.1.length := by
  have bounds := occurrences_bounded shape valid
  have sub : (occurrences q targets).toFinset ⊆ Finset.range q.1.1.length :=
    fun _ h => Finset.mem_range.mpr (List.mem_range.mp (bounds (List.mem_toFinset.mp h)))
  rw [localCheck_iff_range_subset]
  constructor
  · intro all
    have rev : Finset.range q.1.1.length ⊆ (occurrences q targets).toFinset :=
      fun _ h => List.mem_toFinset.mpr (all (List.mem_range.mpr (Finset.mem_range.mp h)))
    simpa [coverage,List.card_toFinset] using congrArg Finset.card (Finset.Subset.antisymm sub rev)
  · intro full k seen
    have eq : (occurrences q targets).toFinset = Finset.range q.1.1.length :=
      Finset.eq_of_subset_of_card_le sub (by
        simpa only [coverage,Finset.card_range,List.card_toFinset] using Nat.le_of_eq full.symm)
    apply List.mem_toFinset.mp
    rw [eq]
    exact Finset.mem_range.mpr (List.mem_range.mp seen)

theorem overlap_decomposition (q : Input) (targets : Targets OptionLabel) :
    additive q targets = coverage q targets + overlap q targets := by
  have le : coverage q targets ≤ additive q targets :=
    (List.dedup_sublist _).length_le
  simp [overlap,Nat.add_sub_of_le le]

def doubleChoices (q : Input) (ts : Targets OptionLabel) : Targets OptionLabel :=
  ts.filter (fun t => (support q t).length == 2)

theorem additive_eq_base_plus {q : Input} (shape : Shape q) (ts : Targets OptionLabel)
    (offered : ∀ t ∈ ts, t ∈ marked q) :
    additive q ts = ts.length + (doubleChoices q ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have upper := support_length_le_two shape (offered t List.mem_cons_self)
    have lower : 1 ≤ (support q t).length := by simp [support]
    have tail := ih (fun u hu => offered u (List.mem_cons_of_mem _ hu))
    have score : additive q (t :: ts) = (support q t).length + additive q ts := by simp [additive,occurrences]
    by_cases two : (support q t).length = 2
    · simp [doubleChoices,two,score,tail]
      omega
    · have one : (support q t).length = 1 := by omega
      simp [doubleChoices,one,score,tail]
      omega

theorem doubleChoices_bound {q : Input} {ts : Targets OptionLabel} (valid : verifyTargets q ts = true)
    (allowed : List Color) (contains : ∀ t ∈ ts, (support q t).length = 2 → t.2.2 ∈ allowed) :
    (doubleChoices q ts).length ≤ allowed.length := by
  have sub : List.Sublist (doubleChoices q ts) ts := List.filter_sublist
  have distinct : ((doubleChoices q ts).map (fun t => t.2.2)).Nodup :=
    (sub.map _).nodup (verifyTargets_exact.mp valid).2.1
  have covered : (doubleChoices q ts).map (fun t => t.2.2) ⊆ allowed := by
    intro c hc
    obtain ⟨t,listed,rfl⟩ := List.mem_map.mp hc
    obtain ⟨used,twice⟩ := List.mem_filter.mp listed
    exact contains t used (beq_iff_eq.mp twice)
  simpa only [List.length_map] using distinct.length_le_of_subset covered

theorem additive_le_base_plus {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (valid : verifyTargets q ts = true) (allowed : List Color)
    (contains : ∀ t ∈ ts, (support q t).length = 2 → t.2.2 ∈ allowed) :
    additive q ts ≤ ts.length + allowed.length := by
  rw [additive_eq_base_plus shape ts (verifyTargets_exact.mp valid).2.2]
  exact Nat.add_le_add_left (doubleChoices_bound valid allowed contains) _

theorem certifies_same {q : Input} (shape : Shape q) (targets : Targets OptionLabel) :
    certifies q targets = MaximumRepair.certifiesSat q targets := by
  by_cases max : verifyMaximum q targets = true
  · have valid : verifyTargets q targets = true := verified_targets max
    simp only [certifies,MaximumRepair.certifiesSat,max,Bool.true_and]
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (coverage_exact shape valid).symm)
  · have off := Bool.eq_false_iff.mpr max
    simp [certifies,MaximumRepair.certifiesSat,off]

theorem certifies_iff_exists {q : Input} (shape : Shape q) :
    HasTransversal q.1 ↔ ∃ ts, certifies q ts = true := by
  simpa only [certifies_same shape] using certifiesSat_iff_exists shape

def Optimal (q : Input) (ts : Targets OptionLabel) : Prop :=
  verifyMaximum q ts = true ∧
    ∀ other, verifyMaximum q other = true → coverage q other ≤ coverage q ts

theorem exists_optimal {q : Input} (shape : Shape q) : ∃ ts, Optimal q ts := by
  classical
  obtain ⟨m,largest⟩ := exists_maximum shape
  obtain ⟨seed,_,checked⟩ := encode_maximum shape m largest
  let feasible (k : Nat) := ∃ ts, verifyMaximum q ts = true ∧ coverage q ts = k
  have start : feasible (coverage q seed) := ⟨seed,checked,rfl⟩
  obtain ⟨ts,best,score⟩ := Nat.findGreatest_spec (P := feasible)
    (coverage_le_rows shape (verified_targets checked)) start
  refine ⟨ts,best,fun other ready => ?_⟩
  rw [score]
  exact Nat.le_findGreatest (coverage_le_rows shape (verified_targets ready)) ⟨other,ready,rfl⟩

theorem optimal_full_iff {q : Input} (shape : Shape q) {ts : Targets OptionLabel} (best : Optimal q ts) :
    coverage q ts = q.1.1.length ↔ HasTransversal q.1 := by
  constructor
  · intro full
    exact (certifies_iff_exists shape).mpr ⟨ts,by simp [certifies,best.1,full]⟩
  · intro sat
    obtain ⟨other,answer⟩ := (certifies_iff_exists shape).mp sat
    have result : verifyMaximum q other = true ∧ coverage q other = q.1.1.length := by
      simpa only [certifies,Bool.and_eq_true,beq_iff_eq] using answer
    have lower := best.2 other result.1
    exact le_antisymm (coverage_le_rows shape (verified_targets best.1)) (result.2 ▸ lower)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage
