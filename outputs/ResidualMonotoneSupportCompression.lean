import ResidualMonotoneSupportModels
import ResidualMonotoneSynthesisSource

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open MonotoneSynthesis (ValidTable rows positions phases combinations_iff rows_iff positions_nodup)

def signature (r : MonotoneSynthesis.Row) : Pattern := r.interior.map fun (v, b) => (v, !b)

theorem signature_active (r : MonotoneSynthesis.Row) (q : Nat) : activeAt (signature r) q = r.activeAt q := by
  have same : ∀ a b : Bool, (a == !b) = (a != b) := by decide
  simp [activeAt, signature, MonotoneSynthesis.Row.activeAt, List.all_map, Function.comp_def, same]

theorem signature_listed {k : Nat} {s : Bool} {r : MonotoneSynthesis.Row}
    (listed : r ∈ rows k s) : signature r ∈ guards k := by
  obtain ⟨_, coords, nonempty, budget⟩ := rows_iff.mp listed
  apply guards_iff.mpr
  exact ⟨by simpa [signature, List.map_map, Function.comp_def] using coords,
    by simpa [signature] using nonempty, by simp [signature]; omega⟩

noncomputable def picked (k : Nat) (take : MonotoneSynthesis.Row → Bool) (s : Bool) (g : Pattern) : Bool :=
  open Classical in decide (∃ r ∈ rows k s, signature r = g ∧ take r = true)

noncomputable def poolBit (k : Nat) (offer : Nat → Nat → Bool) (_ : Bool) (g : Pattern) (v : Nat) : Bool :=
  open Classical in decide (∃ q ∈ phases k, activeAt g q = true ∧ offer v q = true)

private theorem picked_iff {k take s g} : picked k take s g = true ↔
    ∃ r ∈ rows k s, signature r = g ∧ take r = true := by simp [picked]

private theorem poolBit_iff {k offer s g v} : poolBit k offer s g v = true ↔
    ∃ q ∈ phases k, activeAt g q = true ∧ offer v q = true := by simp [poolBit]

private theorem pool_member {k offer take s r v} (valid : ValidTable k offer take)
    (listed : r ∈ rows k s) (chosen : take r = true) (inSide : v ∈ positions s)
    (present : poolBit k offer s (signature r) v = true) : v ∈ r.exterior := by
  obtain ⟨q, range, active, offered⟩ := poolBit_iff.mp present
  by_contra absent
  have off := valid.gate s r listed q range (by simpa only [signature_active] using active) v inSide absent chosen
  simp [off] at offered

private theorem offered_somewhere {k offer take s v} (valid : ValidTable k offer take)
    (member : v ∈ positions s) : ∃ q ∈ phases k, offer v q = true := by
  cases s
  · obtain ⟨q, seen, left, _⟩ := valid.cover v member 6 (by decide)
    exact ⟨q, seen, left⟩
  · obtain ⟨q, seen, _, right⟩ := valid.cover 0 (by decide) v member
    exact ⟨q, seen, right⟩

theorem table_of_row_table {k offer take} (valid : ValidTable k offer take)
    (pin : offer 1 0 = true) (half : Table.excludesHalf k offer) :
    Table k offer (picked k take) (poolBit k offer) := by
  classical
  refine ⟨valid.cover, ⟨valid.pinLeft, valid.pinRight, pin⟩, half, valid.cap, ?_, ?_, ?_, ?_⟩
  · intro s g _ v _ q range active on
    exact poolBit_iff.mpr ⟨q, range, active, on⟩
  · intro s g guard chosen p combo
    obtain ⟨r, listed, same, taken⟩ := picked_iff.mp chosen
    subst g
    obtain ⟨pSub, pLen⟩ := combinations_iff.mp combo
    obtain ⟨_, _, nonempty, room⟩ := rows_iff.mp listed
    by_contra missing
    have incl : p.toFinset ⊆ r.exterior.toFinset := by
      intro v used
      have inP := List.mem_toFinset.mp used
      have yes : poolBit k offer s (signature r) v = true := by
        cases h : poolBit k offer s (signature r) v
        · exact (missing ⟨v, inP, h⟩).elim
        · rfl
      exact List.mem_toFinset.mpr (pool_member valid listed taken (pSub.subset inP) yes)
    have low : p.toFinset.card = 4 - (signature r).length := by
      rw [List.toFinset_card_of_nodup (pSub.nodup (positions_nodup s)), pLen]
    have high := (Finset.card_le_card incl).trans (List.toFinset_card_le r.exterior)
    simp only [signature, List.length_map] at low
    omega
  · intro s q hq
    obtain ⟨r, listed, active, chosen⟩ := valid.reject s q hq
    exact ⟨signature r, signature_listed listed, (signature_active r q).trans active,
      picked_iff.mpr ⟨r, listed, rfl, chosen⟩⟩
  · intro s x _
    by_contra misses
    have low : picked k take s [(x, false)] = true := by
      cases e : picked k take s [(x, false)]
      · exact (misses (Or.inl e)).elim
      · rfl
    have high : picked k take s [(x, true)] = true := by
      cases e : picked k take s [(x, true)]
      · exact (misses (Or.inr e)).elim
      · rfl
    obtain ⟨r, rUsed, rSig, rTake⟩ := picked_iff.mp low
    obtain ⟨t, tUsed, tSig, tTake⟩ := picked_iff.mp high
    have inside : (positions s).toFinset ⊆ r.exterior.toFinset ∪ t.exterior.toFinset := by
      intro v used
      have member := List.mem_toFinset.mp used
      obtain ⟨q, hq, on⟩ := offered_somewhere valid member
      cases bit : q.testBit x
      · have active : activeAt (signature r) q = true := by simp [rSig, activeAt, bit]
        apply Finset.mem_union_left
        exact List.mem_toFinset.mpr (pool_member valid rUsed rTake member (poolBit_iff.mpr ⟨q, hq, active, on⟩))
      · have active : activeAt (signature t) q = true := by simp [tSig, activeAt, bit]
        apply Finset.mem_union_right
        exact List.mem_toFinset.mpr (pool_member valid tUsed tTake member (poolBit_iff.mpr ⟨q, hq, active, on⟩))
    have rLen : r.interior.length = 1 := by simpa [signature] using congrArg List.length rSig
    have tLen : t.interior.length = 1 := by simpa [signature] using congrArg List.length tSig
    have capR := (rows_iff.mp rUsed).2.2.2
    have capT := (rows_iff.mp tUsed).2.2.2
    have rCard := List.toFinset_card_le r.exterior
    have tCard := List.toFinset_card_le t.exterior
    have total := (Finset.card_le_card inside).trans (Finset.card_union_le _ _)
    have six : (positions s).toFinset.card = 6 := by cases s <;> decide
    omega

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis
