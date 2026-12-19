import ResidualLinearTwoPinRingLift

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL Finset DistinctSupports

theorem successor_lt {n i : Nat} (inside : i < n) : Ring.successor n i < n := by
  unfold Ring.successor
  split <;> omega

theorem successor_ne {n i : Nat} (large : 2 ≤ n) (_inside : i < n) : Ring.successor n i ≠ i := by
  unfold Ring.successor
  split <;> omega

private theorem successor_inj {n i j : Nat} (_hi : i < n) (_hj : j < n)
    (same : Ring.successor n i = Ring.successor n j) : i = j := by
  unfold Ring.successor at same
  split at same <;> split at same <;> omega

private theorem successor_twice_ne {n i : Nat} (large : 3 ≤ n) (_inside : i < n) :
    Ring.successor n (Ring.successor n i) ≠ i := by
  unfold Ring.successor
  by_cases last : i+1=n <;> simp [last] <;> split <;> omega

private theorem successor_parity {m i : Nat} (_inside : i < 2*(m+2)) :
    Ring.successor (2*(m+2)) i % 2 ≠ i % 2 := by
  unfold Ring.successor
  split <;> omega

def ends (n i : Nat) : Finset Nat := {i,Ring.successor n i}

private theorem ends_contact {n i j k : Nat} (hi : i < n) (hj : j < n) (apart : i ≠ j)
    (left : k ∈ ends n i) (right : k ∈ ends n j) :
    (k = i ∧ Ring.successor n j = i) ∨ (k = j ∧ Ring.successor n i = j) := by
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at left right
  rcases left with rfl | rfl <;> rcases right with h | h
  · exact (apart h).elim
  · exact .inl ⟨rfl,h.symm⟩
  · exact .inr ⟨h,h⟩
  · exact (apart (successor_inj hi hj h)).elim

theorem ends_one_overlap {n i j : Nat} (large : 3 ≤ n) (hi : i < n) (hj : j < n) (apart : i ≠ j) :
    ((ends n i) ∩ (ends n j)).card ≤ 1 := by
  by_cases link : Ring.successor n j = i
  · have notBack : Ring.successor n i ≠ j := by
      rw [← link]
      exact successor_twice_ne large hj
    apply (Finset.card_le_card (t := ({i} : Finset Nat)) ?_).trans (by simp)
    intro k present
    rcases ends_contact hi hj apart (Finset.mem_inter.mp present).1 (Finset.mem_inter.mp present).2 with h | h
    · simpa using h.1
    · exact (notBack h.2).elim
  · apply (Finset.card_le_card (t := ({j} : Finset Nat)) ?_).trans (by simp)
    intro k present
    rcases ends_contact hi hj apart (Finset.mem_inter.mp present).1 (Finset.mem_inter.mp present).2 with h | h
    · exact (link h.2).elim
    · simpa using h.1

theorem matching_disjoint {m i j : Nat} (hi : i < 2*(m+2)) (hj : j < 2*(m+2))
    (apart : i ≠ j) (samePin : i % 2 = j % 2) : Disjoint (ends (2*(m+2)) i) (ends (2*(m+2)) j) := by
  apply Finset.disjoint_left.mpr
  intro k kl kr
  rcases ends_contact hi hj apart kl kr with h | h
  · exact successor_parity hj (congrArg (· % 2) h.2 |>.trans samePin)
  · exact successor_parity hi (congrArg (· % 2) h.2 |>.trans samePin.symm)

theorem edge_support (n v i : Nat) : support (edge n v i) = (ends n i).image (name v) := by
  simp [edge,support,ends]

theorem guard_support (n v i : Nat) :
    support (guardedEdge n v i) = insert (i % 2) ((ends n i).image (name v)) := by
  simp [guardedEdge,edge,support,ends]

private theorem image_names_large {v x : Nat} {s : Finset Nat} (h : x ∈ s.image (name v)) : 2 ≤ x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact name_large v i

private theorem images_disjoint {u v : Nat} (apart : u ≠ v) (s t : Finset Nat) :
    Disjoint (s.image (name u)) (t.image (name v)) := by
  apply Finset.disjoint_left.mpr
  intro x l r
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp l
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp r
  exact apart (name_eq.mp (same.trans eq.symm)).1

private theorem image_overlap {v : Nat} {s t : Finset Nat} {x : Nat}
    (l : x ∈ s.image (name v)) (r : x ∈ t.image (name v)) : x ∈ (s∩t).image (name v) := by
  obtain ⟨i,hi,same⟩ := Finset.mem_image.mp l
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp r
  have indices : i = j := (name_eq.mp (same.trans eq.symm)).2
  exact Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,indices ▸ hj⟩,same⟩

private theorem guard_has_three {m v i : Nat} (hi : i < 2*(m+2)) :
    (guardedEdge (2*(m+2)) v i).length = 3 ∧ (support (guardedEdge (2*(m+2)) v i)).card = 3 := by
  refine ⟨rfl,?_⟩
  rw [guard_support,Finset.card_insert_of_notMem,Finset.card_image_of_injective]
  · exact congrArg (·+1) (Finset.card_pair (Ne.symm (successor_ne (by omega) hi)))
  · exact fun _ _ same => (name_eq.mp same).2
  · exact fun h => by have := image_names_large h; omega

theorem guard_overlap {m u v i j : Nat} (hi : i < 2*(m+2)) (hj : j < 2*(m+2))
    (different : guardedEdge (2*(m+2)) u i ≠ guardedEdge (2*(m+2)) v j) :
    (support (guardedEdge (2*(m+2)) u i) ∩ support (guardedEdge (2*(m+2)) v j)).card ≤ 1 := by
  set n := 2*(m+2)
  rw [guard_support,guard_support]
  by_cases owners : u = v
  · subst v
    have apart : i ≠ j := fun same => different (by rw [same])
    by_cases pin : i % 2 = j % 2
    · apply (Finset.card_le_card (t := ({i % 2} : Finset Nat)) ?_).trans (by simp)
      intro x used
      obtain ⟨first,second⟩ := Finset.mem_inter.mp used
      rcases Finset.mem_insert.mp first with eq | live
      · simpa using eq
      · rcases Finset.mem_insert.mp second with eq | other
        · exact (by have := image_names_large live; omega : False).elim
        · obtain ⟨k,both,_⟩ := Finset.mem_image.mp (image_overlap live other)
          exact (Finset.disjoint_left.mp (matching_disjoint hi hj apart pin)
            (Finset.mem_inter.mp both).1 (Finset.mem_inter.mp both).2).elim
    · refine (Finset.card_le_card (t := (ends n i ∩ ends n j).image (name u)) ?_).trans
        (Finset.card_image_le.trans (ends_one_overlap (by omega) hi hj apart))
      intro x used
      obtain ⟨first,second⟩ := Finset.mem_inter.mp used
      rcases Finset.mem_insert.mp first with eq | live <;> rcases Finset.mem_insert.mp second with eq' | other
      · exact (pin (eq.symm.trans eq')).elim
      · exact (by have := image_names_large other; omega : False).elim
      · exact (by have := image_names_large live; omega : False).elim
      · exact image_overlap live other
  · apply (Finset.card_le_card (t := ({i % 2} : Finset Nat)) ?_).trans (by simp)
    intro x used
    obtain ⟨first,second⟩ := Finset.mem_inter.mp used
    rcases Finset.mem_insert.mp first with eq | live
    · simpa using eq
    · rcases Finset.mem_insert.mp second with eq | other
      · exact (by have := image_names_large live; omega : False).elim
      · exact (Finset.disjoint_left.mp (images_disjoint owners ..) live other).elim

theorem mixed_overlap (n v i : Nat) (r : Clause Nat) (j : Nat) :
    (support (guardedEdge n v i) ∩ support (payloadRow r j)).card ≤ 1 := by
  rw [guard_support,payload_support]
  apply (Finset.card_le_card (t := ({name v (2*j)} : Finset Nat)) ?_).trans (by simp)
  intro x used
  obtain ⟨first,second⟩ := Finset.mem_inter.mp used
  obtain ⟨w,_,matched⟩ := Finset.mem_image.mp second
  rcases Finset.mem_insert.mp first with pin | core
  · have large := name_large w (2*j)
    omega
  · obtain ⟨k,_,got⟩ := Finset.mem_image.mp core
    have same := name_eq.mp (got.trans matched.symm)
    rw [same.1] at *
    simpa using matched.symm

theorem payload_disjoint {r s : Clause Nat} {i j : Nat} (apart : i ≠ j) :
    Disjoint (support (payloadRow r i)) (support (payloadRow s j)) := by
  rw [payload_support,payload_support]
  apply Finset.disjoint_left.mpr
  intro x left right
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp left
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp right
  have same := (name_eq.mp (hu.trans hv.symm)).2
  omega

private theorem guard_source {f : CNF Nat} {r : Clause Nat} (h : r ∈ guards f) :
    ∃ v i, i < period f ∧ r = guardedEdge (period f) v i := by
  obtain ⟨v,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact ⟨v,i,List.mem_range.mp hi,rfl⟩

/-- Each source row has three distinct names. Different rows may share their support. -/
def TripleRows (f : CNF Nat) : Prop :=
  ∀ r ∈ f, r.length = 3 ∧ (support r).card = 3

theorem lift_linear_of_rows {f : CNF Nat} (shape : TripleRows f) : HornPair.LinearThree (lift f) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with guard | pay
    · obtain ⟨v,i,used,rfl⟩ := guard_source guard
      exact guard_has_three used
    · obtain ⟨c,i,used,rfl⟩ := payload_source pay
      have s := shape c (List.mem_iff_getElem?.mpr ⟨i,used⟩)
      exact ⟨by simpa [payloadRow,Clause.relabel] using s.1,
        by rw [payload_support,Finset.card_image_of_injective _ (fun _ _ eq => (name_eq.mp eq).1)]; exact s.2⟩
  · intro r hr s hs apart
    rcases List.mem_append.mp hr with lr | lp <;> rcases List.mem_append.mp hs with rr | rp
    · obtain ⟨u,i,hi,rfl⟩ := guard_source lr
      obtain ⟨v,j,hj,rfl⟩ := guard_source rr
      exact guard_overlap hi hj apart
    · obtain ⟨u,i,_,rfl⟩ := guard_source lr
      obtain ⟨c,j,_,rfl⟩ := payload_source rp
      exact mixed_overlap ..
    · obtain ⟨c,i,_,rfl⟩ := payload_source lp
      obtain ⟨u,j,_,rfl⟩ := guard_source rr
      rw [Finset.inter_comm]
      exact mixed_overlap ..
    · obtain ⟨c,i,atI,rfl⟩ := payload_source lp
      obtain ⟨d,j,atJ,rfl⟩ := payload_source rp
      have away : i ≠ j := by
        rintro rfl
        obtain rfl := Option.some.inj (atI.symm.trans atJ)
        exact apart rfl
      rw [Finset.disjoint_iff_inter_eq_empty.mp (payload_disjoint away),Finset.card_empty]
      decide

theorem lift_linear {f : CNF Nat} (shape : DistinctThree f) : HornPair.LinearThree (lift f) :=
  lift_linear_of_rows shape.1

theorem binary_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ binaryPart f) : r.length = 2 := by
  obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  rfl

theorem payload_width_of_rows {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat}
    (used : r ∈ payload f) : r.length = 3 := by
  obtain ⟨c,i,hit,rfl⟩ := payload_source used
  simpa [payloadRow,Clause.relabel] using (shape c (List.mem_iff_getElem?.mpr ⟨i,hit⟩)).1

theorem payload_width {f : CNF Nat} (shape : DistinctThree f) {r : Clause Nat} (used : r ∈ payload f) : r.length = 3 :=
  payload_width_of_rows shape.1 used

theorem no_unit {f : CNF Nat} (shape : DistinctThree f) : SevenDiagrams.hasUnit (lift f,pins) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,unit⟩ := (SevenDiagrams.hasUnit_exact (lift f) pins).mp yes
  rw [lift_pins] at unit
  rcases List.mem_append.mp unit with binary | ternary
  · have impossible := binary_width binary
    simp at impossible
  · have impossible := payload_width shape ternary
    simp at impossible

theorem smallRows_exact_of_rows {f : CNF Nat} (shape : TripleRows f) :
    SemanticSupport.SignedSaturation.smallRows (cofactor f) = binaryPart f := by
  rw [SemanticSupport.SignedSaturation.smallRows,cofactor,List.filter_append]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro r used
    simp [payload_width_of_rows shape used]
  · intro r used
    simp [binary_width used]

theorem smallRows_exact {f : CNF Nat} (shape : DistinctThree f) :
    SemanticSupport.SignedSaturation.smallRows (cofactor f) = binaryPart f :=
  smallRows_exact_of_rows shape.1

theorem lift_rows (f : CNF Nat) : (lift f).length = f.distinctVars.length * period f + f.length := by
  have count (vs : List Nat) :
      (vs.flatMap (fun v => (List.range (period f)).map (guardedEdge (period f) v))).length = vs.length * period f := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact Nat.add_comm _ _
  simp only [lift,guards,payload,List.length_append,count,List.length_map,List.length_zipIdx]

end CanonicalResidual.LinearTwoPinMinimum.RingLift
