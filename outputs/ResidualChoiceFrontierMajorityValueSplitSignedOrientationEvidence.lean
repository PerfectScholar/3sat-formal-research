import ResidualChoiceFrontierMajorityValueSplitSignedOrientation

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

def sampleOf (f : Form) (b : Nat → Bool) : List Nat := (visible f).filter b

theorem sampleOf_reads (f : Form) (b : Nat → Bool) {v : Nat} (live : v ∈ visible f) :
    (sampleOf f b).contains v = b v := by
  cases h : b v <;> simp [sampleOf,h,live]

private theorem request_seen {f : Form} {v p : Nat} (used : (v,p) ∈ requests f) :
    v ∈ visible f ∧ p ∈ visible f :=
  ⟨List.mem_flatMap.mpr ⟨(v,p),used,by simp⟩,List.mem_flatMap.mpr ⟨(v,p),used,by simp⟩⟩

theorem source_row_seen {f : Form} {t : Triple} (on : t ∈ f) :
    t.1 ∈ visible f ∧ t.2.1 ∈ visible f ∧ t.2.2 ∈ visible f := by
  have edges : (t.1,t.2.2) ∈ requests f := List.mem_flatMap.mpr ⟨t,on,by simp [rowRequests]⟩
  have mid : (t.2.1,t.2.1) ∈ requests f := List.mem_flatMap.mpr ⟨t,on,by simp [rowRequests]⟩
  exact ⟨(request_seen edges).1,(request_seen mid).1,(request_seen edges).2⟩

theorem alternative_control_seen {f : Form} {p : Choice} (hp : p ∈ alternatives f)
    {u : Nat × Nat} (live : u ∈ rowRequests p.2.2) : u.2 ∈ visible f := by
  obtain ⟨t,ht,eq⟩ := alternatives_iff.mp hp
  obtain ⟨a,b,c⟩ := source_row_seen (List.fst_mem_of_mem_zipIdx ht)
  rw [eq] at live
  cases h : p.2.1 <;> simp only [h,row,ite_true,rowRequests,List.mem_cons,List.not_mem_nil,or_false] at live
  · rcases live with rfl | rfl | rfl <;> assumption
  · rcases live with rfl | rfl | rfl <;> assumption

theorem sampleOf_source {f : Form} {b : Nat → Bool} (pass : Source f b) : Source f (sampleOf f b).contains := by
  intro t used
  have ⟨x,y,z⟩ := source_row_seen used
  simpa only [rowHolds,sampleOf_reads f b x,sampleOf_reads f b y,sampleOf_reads f b z] using pass t used

theorem sampleOf_different {f : Form} {p q : Choice} {b : Nat → Bool} (hp : p ∈ alternatives f)
    (hq : q ∈ alternatives f) (diff : different b p q) : different (sampleOf f b).contains p q := by
  obtain ⟨x,hx,y,hy,eq,no⟩ := diff
  have u := sampleOf_reads f b (alternative_control_seen hp hx)
  have v := sampleOf_reads f b (alternative_control_seen hq hy)
  exact ⟨x,hx,y,hy,eq,fun h => no (u.symm.trans (h.trans v))⟩

private noncomputable def evidence (f : Form) (pq : PairOfChoices) : Option (List Nat) := by
  classical
  exact if h : BadPair f pq.1 pq.2 then some (sampleOf f (Classical.choose h)) else none

noncomputable def completeEvidence (f : Form) : Samples := (pairs f).filterMap (evidence f)

theorem completeEvidence_count (f : Form) : (completeEvidence f).length ≤ 4 * f.length ^ 2 :=
  (List.length_filterMap_le _ _).trans (pairs_length f).le

theorem completeEvidence_each {f : Form} {w : List Nat} (live : w ∈ completeEvidence f) :
    Source f w.contains ∧ w.Sublist (visible f) := by
  classical
  obtain ⟨pair,_,printed⟩ := List.mem_filterMap.mp live
  by_cases h : BadPair f pair.1 pair.2
  · have eq : sampleOf f (Classical.choose h) = w := by simpa [evidence,dite_eq_left h] using printed
    subst w
    exact ⟨sampleOf_source (Classical.choose_spec h).1,List.filter_sublist ..⟩
  · simp [evidence,dite_eq_right h] at printed

theorem completeEvidence_full (f : Form) : CompleteSamples f (completeEvidence f) := by
  classical
  intro p hp q hq bad
  let b := Classical.choose bad
  have issue := (Classical.choose_spec bad).2
  have inList : sampleOf f b ∈ completeEvidence f := List.mem_filterMap.mpr
    ⟨(p,q),pairs_iff.mpr ⟨hp,hq⟩,by simp [evidence,dite_eq_left bad,b]⟩
  exact (excludes_exact ..).mpr ⟨_,inList,sampleOf_different hp hq issue⟩

theorem completeEvidence_checks {f : Form} (bad : NoOrder f) : check (f,completeEvidence f) = true :=
  check_complete_with_samples (fun _ hw => (completeEvidence_each hw).1) (completeEvidence_full f) bad

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
