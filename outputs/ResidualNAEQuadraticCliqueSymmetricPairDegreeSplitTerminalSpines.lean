import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBoundedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1400000

def width (n : Nat) : Nat := 2*n+2

def address {n : Nat} (i : Fin n) (j : Nat) : Nat := i.val*width n+j

def terminal {n : Nat} (i : Fin n) : Nat := address i (i.val%2)

theorem address_div {n : Nat} (i : Fin n) {j : Nat} (room : j < width n) : address i j/width n = i.val := by
  have pos : 0 < width n := by unfold width; omega
  unfold address
  rw [Nat.mul_comm i.val,Nat.mul_add_div pos,Nat.div_eq_of_lt room,Nat.add_zero]

theorem address_mod {n : Nat} (i : Fin n) {j : Nat} (room : j < width n) : address i j%width n = j := by
  unfold address
  rw [Nat.mul_comm i.val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt room]

theorem address_parity {n : Nat} (i : Fin n) (j : Nat) : address i j%2 = j%2 := by
  have even : width n%2 = 0 := by unfold width; omega
  unfold address
  simp [Nat.add_mod,Nat.mul_mod,even]

inductive SyncEvent (n : Nat) where
  | wire (i : Fin n) (slot : Nat)
  | contact (left right : Fin n)
  deriving DecidableEq

def ends {n : Nat} : SyncEvent n → Key
  | .wire i j => (address i j,address i (j+1))
  | .contact i j => (address i (2*j.val+2),address j (2*i.val+3))

def events {n : Nat} (label : Fin n → Nat) : List (SyncEvent n) :=
  ((List.finRange n).flatMap fun i => (List.range (width n-1)).map (.wire i ·)) ++
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => decide (i < j) && (label i == label j)).map (.contact i ·)

theorem wire_mem {n : Nat} (label : Fin n → Nat) (i : Fin n) {j : Nat} (room : j+1 < width n) :
    SyncEvent.wire i j ∈ events label :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩)

theorem contact_mem {n : Nat} {label : Fin n → Nat} {i j : Fin n} (before : i < j) (same : label i = label j) :
    SyncEvent.contact i j ∈ events label :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨decide_eq_true before,beq_iff_eq.mpr same⟩⟩,rfl⟩⟩)

theorem event_valid {n : Nat} {label : Fin n → Nat} {e : SyncEvent n} (used : e ∈ events label) :
    match e with
    | .wire _ j => j+1 < width n
    | .contact i j => i < j ∧ label i = label j := by
  rcases List.mem_append.mp used with wire | link
  · obtain ⟨i,_,part⟩ := List.mem_flatMap.mp wire
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp part
    have room := List.mem_range.mp hj
    dsimp only
    omega
  · obtain ⟨i,_,part⟩ := List.mem_flatMap.mp link
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp part
    obtain ⟨before,same⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2
    exact ⟨of_decide_eq_true before,beq_iff_eq.mp same⟩

def clean {n : Nat} (s : Nat → Int) (i : Fin n) : Prop :=
  ∀ j, j+1 < width n → s (address i j) = s (address i (j+1))

private theorem clean_start {n : Nat} {s : Nat → Int} {i : Fin n} (h : clean s i) {j : Nat}
    (room : j < width n) : s (address i j) = s (address i 0) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (h j room).symm.trans (ih (by omega))

theorem clean_read {n : Nat} {s : Nat → Int} {i : Fin n} (h : clean s i) {j : Nat}
    (room : j < width n) : s (address i j) = s (terminal i) := by
  have ti : i.val%2 < width n := by unfold width; omega
  exact (clean_start h room).trans (clean_start h ti).symm

noncomputable def rounded {n : Nat} (label : Fin n → Nat) (s : Nat → Int) (v : Nat) : Int := by
  classical
  exact if h : ∃ i, label i = v ∧ clean s i then s (terminal (Classical.choose h)) else 0

theorem rounded_value {n : Nat} {label : Fin n → Nat} {s : Nat → Int} {v : Nat}
    (h : ∃ i, label i = v ∧ clean s i) :
    ∃ i, label i = v ∧ clean s i ∧ s (terminal i) = rounded label s v := by
  classical
  refine ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2,?_⟩
  simp only [rounded,dite_eq_left h]

theorem rounded_ternary {n : Nat} {label : Fin n → Nat} {s : Nat → Int} (hs : Ternary s) :
    Ternary (rounded label s) := by
  classical
  intro v
  unfold rounded
  split
  · exact hs _
  · exact .inr (.inl rfl)

def differs {n : Nat} (s : Nat → Int) (e : SyncEvent n) : Bool := s (ends e).1 != s (ends e).2

def changed {n : Nat} (label : Fin n → Nat) (s : Nat → Int) (t : Nat → Int) : List (Fin n) :=
  (List.finRange n).filter fun i => s (terminal i) != t (label i)

def changes {n : Nat} (label : Fin n → Nat) (s t : Nat → Int) : Nat := (changed label s t).length

def discrepancies {n : Nat} (label : Fin n → Nat) (s : Nat → Int) : Nat := ((events label).filter (differs s)).length

private def receiptFor {n : Nat} (label : Fin n → Nat) (s t : Nat → Int) (i : Fin n) : SyncEvent n → Prop
  | .wire j _ => i = j
  | .contact a b => (i = a ∧ s (terminal b) = t (label b)) ∨ (i = b ∧ s (terminal a) = t (label a))

private theorem separate_receipts {n : Nat} {label : Fin n → Nat} {s t : Nat → Int} {i j : Fin n}
    (hi : s (terminal i) ≠ t (label i)) (hj : s (terminal j) ≠ t (label j)) {e : SyncEvent n}
    (a : receiptFor label s t i e) (b : receiptFor label s t j e) : i = j := by
  cases e with
  | wire k w => exact a.trans b.symm
  | contact p q =>
    rcases a with ⟨rfl,okQ⟩ | ⟨rfl,okP⟩ <;> rcases b with ⟨rfl,other⟩ | ⟨rfl,other⟩
    · rfl
    · exact (hj okQ).elim
    · exact (hj okP).elim
    · rfl

theorem left_room {n : Nat} (j : Fin n) : 2*j.val+2 < width n := by
  unfold width
  have h := j.isLt
  omega

theorem right_room {n : Nat} {i j : Fin n} (before : i < j) : 2*i.val+3 < width n := by
  unfold width
  have h := j.isLt
  change i.val < j.val at before
  omega

private theorem changed_receipt {n : Nat} (label : Fin n → Nat) (s : Nat → Int) (i : Fin n)
    (changed : s (terminal i) ≠ rounded label s (label i)) :
    ∃ e ∈ (events label).filter (differs s), receiptFor label s (rounded label s) i e := by
  classical
  by_cases intact : clean s i
  · obtain ⟨j,labelEq,other,roundEq⟩ := rounded_value (label := label) (s := s) (v := label i) ⟨i,rfl,intact⟩
    have read : s (terminal j) = rounded label s (label j) := by rwa [labelEq]
    have ne : i ≠ j := fun same => changed (by simpa only [← same] using roundEq)
    have conflict : s (terminal i) ≠ s (terminal j) := fun eq => changed (eq.trans roundEq)
    rcases lt_or_gt_of_ne ne with before | after
    · refine ⟨.contact i j,List.mem_filter.mpr ⟨contact_mem before labelEq.symm,?_⟩,.inl ⟨rfl,read⟩⟩
      apply bne_iff_ne.mpr
      change s (address i (2*j.val+2)) ≠ s (address j (2*i.val+3))
      rw [clean_read intact (left_room j),clean_read other (right_room before)]
      exact conflict
    · refine ⟨.contact j i,List.mem_filter.mpr ⟨contact_mem after labelEq,?_⟩,.inr ⟨rfl,read⟩⟩
      apply bne_iff_ne.mpr
      change s (address j (2*i.val+2)) ≠ s (address i (2*j.val+3))
      rw [clean_read other (left_room i),clean_read intact (right_room after)]
      exact conflict.symm
  · unfold clean at intact
    push Not at intact
    obtain ⟨j,room,broken⟩ := intact
    exact ⟨.wire i j,List.mem_filter.mpr ⟨wire_mem label i room,bne_iff_ne.mpr broken⟩,rfl⟩

theorem changes_le_discrepancies {n : Nat} (label : Fin n → Nat) (s : Nat → Int) :
    changes label s (rounded label s) ≤ discrepancies label s := by
  classical
  let xs := changed label s (rounded label s)
  let bad := (events label).filter (differs s)
  have ne {i : Fin n} (hi : i ∈ xs) : s (terminal i) ≠ rounded label s (label i) :=
    bne_iff_ne.mp (List.mem_filter.mp hi).2
  have route (i : Fin n) : ∃ e : SyncEvent n, i ∈ xs → e ∈ bad ∧ receiptFor label s (rounded label s) i e := by
    by_cases hi : i ∈ xs
    · obtain ⟨e,seen,loc⟩ := changed_receipt label s i (ne hi)
      exact ⟨e,fun _ => ⟨seen,loc⟩⟩
    · exact ⟨.wire i 0,fun h => (hi h).elim⟩
  choose receipt attached using route
  have unique : (xs.map receipt).Nodup := by
    apply (List.nodup_map_iff_inj_on ((List.nodup_finRange n).filter _)).mpr
    intro i hi j hj eq
    exact separate_receipts (ne hi) (ne hj) (attached i hi).2 (eq ▸ (attached j hj).2)
  have included : xs.map receipt ⊆ bad := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact (attached i hi).1
  simpa only [changes,discrepancies,xs,bad,List.length_map] using unique.length_le_of_subset included

def penalty {n : Nat} (label : Fin n → Nat) (s : Nat → Int) : Int :=
  ((events label).map fun e => (s (ends e).1-s (ends e).2)^2).sum

theorem discrepancies_le_penalty {n : Nat} (label : Fin n → Nat) (s : Nat → Int) :
    (discrepancies label s : Int) ≤ penalty label s := by
  unfold discrepancies penalty
  induction events label with
  | nil => simp
  | cons e rest ih =>
    by_cases same : s (ends e).1 = s (ends e).2
    · have clean : differs s e = false := by simp [differs,same]
      simpa only [List.filter_cons,clean,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,same,sub_self,
        zero_pow (by decide : (2 : Nat) ≠ 0),zero_add] using ih
    · have bad : differs s e = true := bne_iff_ne.mpr same
      have cost := sq_pos_of_ne_zero (sub_ne_zero.mpr same)
      simp only [List.filter_cons,bad,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      omega

theorem repair_bound {n : Nat} (label : Fin n → Nat) (s : Nat → Int) :
    (changes label s (rounded label s) : Int) ≤ penalty label s :=
  (Int.ofNat_le.mpr (changes_le_discrepancies label s)).trans (discrepancies_le_penalty label s)

#print axioms rounded_ternary
#print axioms clean_read
#print axioms changes_le_discrepancies
#print axioms repair_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
