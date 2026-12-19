import ResidualIrredundantFiniteCover
import ResidualMonotoneSupportNumbering

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open MonotoneSynthesis (phases positions combinations_iff positions_nodup)
open CanonicalResidual.FiniteCover

def selected (k : Nat) (take : Bool → Pattern → Bool) (s : Bool) : List Pattern :=
  (guards k).filter (take s)

def retained (k : Nat) (take : Bool → Pattern → Bool) (s : Bool) : List Pattern :=
  minimize (phases k) activeAt (selected k take s)

def prune (k : Nat) (take : Bool → Pattern → Bool) (s : Bool) (g : Pattern) : Bool :=
  decide (g ∈ retained k take s)

def PrivatePhases (k : Nat) (take : Bool → Pattern → Bool) : Prop :=
  ∀ s g, take s g = true → ∃ q ∈ phases k, activeAt g q = true ∧
    ∀ h, take s h = true → activeAt h q = true → h = g

theorem prune_kept {k take s g} (kept : prune k take s g = true) : g ∈ guards k ∧ take s g = true := by
  have remaining : g ∈ retained k take s := of_decide_eq_true kept
  have original := deletionPass_subset (phases k) activeAt (selected k take s) (selected k take s) remaining
  exact List.mem_filter.mp original

private theorem chosen_covers {k offer take support} (valid : Table k offer take support) (s : Bool) :
    CanonicalResidual.FiniteCover.Covers (phases k) activeAt (selected k take s) := by
  intro q seen
  obtain ⟨g, listed, active, chosen⟩ := valid.cut s q seen
  exact ⟨g, List.mem_filter.mpr ⟨listed, chosen⟩, active⟩

theorem prune_table {k offer take support} (valid : Table k offer take support) :
    Table k offer (prune k take) support ∧ PrivatePhases k (prune k take) := by
  constructor
  · refine ⟨valid.cover, valid.pinned, valid.half, valid.cap, valid.link, ?_, ?_, ?_⟩
    · intro s g listed on
      exact valid.guardCap s g listed (prune_kept on).2
    · intro s q seen
      have cover := (minimize_irredundant (chosen_covers valid s)).1
      obtain ⟨g, h, active⟩ := cover q seen
      have kept : prune k take s g = true := decide_eq_true h
      exact ⟨g, (prune_kept kept).1, active, kept⟩
    · intro s x hx
      rcases valid.opposite s x hx with off | off
      · exact Or.inl (Bool.eq_false_iff.mpr fun on => Bool.noConfusion (off.symm.trans (prune_kept on).2))
      · exact Or.inr (Bool.eq_false_iff.mpr fun on => Bool.noConfusion (off.symm.trans (prune_kept on).2))
  · intro s g kept
    obtain ⟨q, inQ, active, only⟩ := (minimize_irredundant (chosen_covers valid s)).2 g (of_decide_eq_true kept)
    exact ⟨q, inQ, active, fun _ h yes => only _ (of_decide_eq_true h) yes⟩

theorem private_no_containment {k take s g h} (privatePhase : PrivatePhases k take)
    (onG : take s g = true) (onH : take s h = true)
    (contained : ∀ q ∈ phases k, activeAt g q = true → activeAt h q = true) : h = g := by
  obtain ⟨q, inQ, active, unique⟩ := privatePhase s g onG
  exact unique h onH (contained q inQ active)

theorem checker_iff_private_table (k : Nat) : (∃ a : Nat → Bool, (checkerFormula k).eval a = true) ↔
    ∃ offer take support, Table k offer take support ∧ PrivatePhases k take := by
  rw [checker_iff_table]
  constructor
  · rintro ⟨offer, take, support, valid⟩
    exact ⟨offer, prune k take, support, prune_table valid⟩
  · rintro ⟨offer, take, support, valid, _⟩
    exact ⟨offer, take, support, valid⟩

private theorem supported_card {k offer take support} (table : Table k offer take support) {s g}
    (listed : g ∈ guards k) (chosen : take s g = true) :
    ((positions s).filter (support s g)).toFinset.card ≤ 3 - g.length := by
  let supportNames := (positions s).filter (support s g)
  by_contra tooMany
  have enough : 4 - g.length ≤ supportNames.length := by
    have cardBound := List.toFinset_card_le supportNames
    change ¬ supportNames.toFinset.card ≤ 3 - g.length at tooMany
    have width := (guards_iff.mp listed).2.2
    omega
  let witnessNames := supportNames.take (4-g.length)
  have order : witnessNames.Sublist (positions s) :=
    (List.take_sublist ..).trans (List.filter_sublist ..)
  have size : witnessNames.length = 4-g.length := by simp [witnessNames, Nat.min_eq_left enough]
  obtain ⟨v, member, off⟩ := table.guardCap s g listed chosen witnessNames (combinations_iff.mpr ⟨order, size⟩)
  have yes := (List.mem_filter.mp ((List.take_sublist ..).subset member)).2
  simp [off] at yes

theorem minimum_support_slots {k offer take support} (table : Table k offer take support) (s : Bool) :
    6 ≤ ∑ g ∈ (selected k take s).toFinset, (3 - g.length) := by
  classical
  let G := (selected k take s).toFinset
  let used (g : Pattern) := ((positions s).filter (support s g)).toFinset
  have covered : (positions s).toFinset ⊆ G.biUnion used := by
    intro v seen
    have inSide := List.mem_toFinset.mp seen
    have offered : ∃ q ∈ phases k, offer v q = true := by
      cases s
      · obtain ⟨q, h, yes, _⟩ := table.cover v inSide 6 (by decide)
        exact ⟨q, h, yes⟩
      · obtain ⟨q, h, _, yes⟩ := table.cover 0 (by decide) v inSide
        exact ⟨q, h, yes⟩
    obtain ⟨q, range, yes⟩ := offered
    obtain ⟨g, listed, active, chosen⟩ := table.cut s q range
    have contains := table.link s g listed v inSide q range active yes
    exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨listed, chosen⟩),
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inSide, contains⟩)⟩
  have enough := (Finset.card_le_card covered).trans Finset.card_biUnion_le
  have count : (positions s).toFinset.card = 6 := by cases s <;> decide
  rw [count] at enough
  apply enough.trans (Finset.sum_le_sum ?_)
  intro g hg
  have valid := List.mem_filter.mp (List.mem_toFinset.mp hg)
  exact supported_card table valid.1 valid.2

theorem cross_unary_no_opposites {k offer take support} (table : Table k offer take support)
    {x : Nat} (column : x ∈ List.range k) (bit : Bool) :
    ¬ (take false [(x, bit)] = true ∧ take true [(x, !bit)] = true) := by
  intro both
  have inGuards (b : Bool) : [(x, b)] ∈ guards k :=
    guards_iff.mpr ⟨List.singleton_sublist.mpr column, by simp, by simp⟩
  let left := ((positions false).filter (support false [(x, bit)])).toFinset
  let right := ((positions true).filter (support true [(x, !bit)])).toFinset
  have smallL : left.card ≤ 2 := supported_card table (inGuards bit) both.1
  have smallR : right.card ≤ 2 := supported_card table (inGuards (!bit)) both.2
  have largeL : (positions false).toFinset.card = 6 := by decide
  have largeR : (positions true).toFinset.card = 6 := by decide
  obtain ⟨v, leftMember, leftOutside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := left) (t := (positions false).toFinset) (by omega)
  obtain ⟨w, rightMember, rightOutside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := right) (t := (positions true).toFinset) (by omega)
  have inL := List.mem_toFinset.mp leftMember
  have inR := List.mem_toFinset.mp rightMember
  obtain ⟨q, range, yesL, yesR⟩ := table.cover v inL w inR
  by_cases same : q.testBit x = bit
  · have active : activeAt [(x, bit)] q = true := by simp [activeAt, same]
    have yes := table.link false [(x, bit)] (inGuards bit) v inL q range active yesL
    exact leftOutside (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inL, yes⟩))
  · have flipped := (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ same
    have active : activeAt [(x, !bit)] q = true := by simp [activeAt, flipped]
    have yes := table.link true [(x, !bit)] (inGuards (!bit)) w inR q range active yesR
    exact rightOutside (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inR, yes⟩))

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.checker_iff_private_table
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.minimum_support_slots
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.cross_unary_no_opposites
