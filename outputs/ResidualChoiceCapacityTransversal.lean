import ResidualChoiceCapacityRepair
import ResidualTransversalClassRelaxation

namespace CanonicalResidual.ChoiceCapacity

open BigOperators

section Counting

variable {I A C : Type} [Fintype I] [DecidableEq C] (p : System I A C)

def fiber (pick : I → A) (c : C) : Finset I := Finset.univ.filter (fun i => p.color (pick i) = c)

def doubled (pick : I → A) : Finset C := (used p pick).filter (fun c => (fiber p pick c).card = 2)

theorem excess_eq_doubled (pick : I → A) (cap : ∀ c, (fiber p pick c).card ≤ 2) :
    Fintype.card I - (used p pick).card = (doubled p pick).card := by
  have counts : Fintype.card I = ∑ c ∈ used p pick, (fiber p pick c).card :=
    Finset.card_eq_sum_card_image (p.color ∘ pick) Finset.univ
  have oneOrTwo : ∀ c ∈ used p pick, (fiber p pick c).card = 1 + (if (fiber p pick c).card = 2 then 1 else 0) := by
    intro c hc
    obtain ⟨i,hit⟩ := (mem_used p).mp hc
    have one : 0 < (fiber p pick c).card := Finset.card_pos.mpr ⟨i,by simp [fiber,hit]⟩
    have two := cap c
    split <;> omega
  rw [Finset.sum_congr rfl oneOrTwo,Finset.sum_add_distrib,← Finset.sum_filter] at counts
  simp only [doubled,Finset.sum_const,smul_eq_mul,mul_one] at counts ⊢
  omega

end Counting

namespace Transversal

open ConflictTransversal ConflictTransversal.ClassRelaxation

abbrev At (q : Input) := Fin q.1.1.length
abbrev OptionLabel := Vertex × Color

/-- Self-conflicting options are filtered from the incidence graph. -/
def system (q : Input) (shape : Shape q) : System (At q) OptionLabel Color where
  offers i x := x.1 ∈ q.1.1[i.val] ∧ HasColor q x.1 x.2 ∧ ¬ Adjacent q.1.2 x.1 x.1
  color := Prod.snd
  conflict x y := HasColor q x.1 x.2 ∧ HasColor q y.1 y.2 ∧ Adjacent q.1.2 x.1 y.1
  withinColor hit := shape.within_class hit.1 hit.2.1 hit.2.2

private theorem row_injective {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) : Function.Injective (fun i => (pick i).1) := by
  intro i j eq
  change (pick i).1 = (pick j).1 at eq
  by_contra distinct
  have order : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  have pair := (List.nodup_flatten.mp shape.bounded.partition).2
  have hi := (valid.1 i).1
  have hj := (valid.1 j).1
  rcases lt_or_gt_of_ne order with before | after
  · exact (List.disjoint_left.mp (pair.rel_getElem_of_lt i.isLt j.isLt before)) hi (by simpa only [eq] using hj)
  · exact (List.disjoint_left.mp (pair.rel_getElem_of_lt j.isLt i.isLt after)) hj (by simpa only [← eq] using hi)

theorem valid_iff_transversal {q : Input} (shape : Shape q) :
    (∃ pick, Valid (system q shape) pick) ↔ HasTransversal q.1 := by
  classical
  constructor
  · rintro ⟨pick,valid⟩
    let hit (v : Vertex) := decide (∃ i, (pick i).1 = v)
    refine ⟨hit,?_,?_⟩
    · intro row seen
      obtain ⟨i,found,atI⟩ := List.mem_iff_getElem.mp seen
      let ix : At q := ⟨i,found⟩
      exact ⟨(pick ix).1,atI ▸ (valid.1 ix).1,decide_eq_true ⟨ix,rfl⟩⟩
    · rintro ⟨v,w⟩ e live
      apply Bool.eq_false_iff.mpr
      intro other
      obtain ⟨i,rfl⟩ : ∃ i, (pick i).1 = v := of_decide_eq_true live
      obtain ⟨j,rfl⟩ : ∃ j, (pick j).1 = w := of_decide_eq_true other
      by_cases same : i = j
      · subst j
        exact (valid.1 i).2.2 (Or.inl e)
      · exact valid.2 i j same ⟨(valid.1 i).2.1,(valid.1 j).2.1,Or.inl e⟩
  · rintro ⟨hit,meets,independent⟩
    have choices (i : At q) : ∃ x : OptionLabel, (system q shape).offers i x ∧ hit x.1 = true := by
      have row : q.1.1[i.val] ∈ q.1.1 := List.getElem_mem i.isLt
      obtain ⟨v,used,selected⟩ := meets _ row
      obtain ⟨c,tag⟩ := (shape.labels_exact v).mp (List.mem_flatten.mpr ⟨_,row,used⟩)
      refine ⟨(v,c),⟨used,tag,?_⟩,selected⟩
      rintro (e | e) <;> exact Bool.false_ne_true ((independent _ e selected).symm.trans selected)
    let pick (i : At q) := Classical.choose (choices i)
    have spec (i : At q) := Classical.choose_spec (choices i)
    refine ⟨pick,fun i => (spec i).1,fun i j _ bad => ?_⟩
    rcases bad.2.2 with left | right
    · exact Bool.false_ne_true ((independent _ left (spec i).2).symm.trans (spec j).2)
    · exact Bool.false_ne_true ((independent _ right (spec j).2).symm.trans (spec i).2)

theorem at_most_two_per_class {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) (c : Color) : (fiber (system q shape) pick c).card ≤ 2 := by
  by_contra exceed
  have more : 2 < (fiber (system q shape) pick c).card := Nat.lt_of_not_ge exceed
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp more
  have label {i : At q} (h : i ∈ fiber (system q shape) pick c) : HasColor q (pick i).1 c := by
    have same : (pick i).2 = c := (Finset.mem_filter.mp h).2
    exact same ▸ (valid.1 i).2.1
  have pair {i j : At q} (hi : i ∈ fiber (system q shape) pick c) (hj : j ∈ fiber (system q shape) pick c)
      (different : i ≠ j) : Exception q c (pick i).1 (pick j).1 :=
    ⟨fun equal => different (row_injective shape valid equal),label hi,label hj,
      fun edge => valid.2 i j different ⟨(valid.1 i).2.1,(valid.1 j).2.1,edge⟩⟩
  rcases shape.one_exception (pair hi hj ij) (pair hi hk ik) with same | swapped
  · exact jk (row_injective shape valid same.2)
  · exact ik (row_injective shape valid swapped.1)

/-- For feasible inputs, the least number of used exceptional classes is exactly the unmatched
row count of an ordinary maximum matching. -/
theorem minimum_exceptions {q : Input} (shape : Shape q) (sat : HasTransversal q.1)
    (maximum : Matching (system q shape))
    (largest : ∀ m : Matching (system q shape), m.colors.card ≤ maximum.colors.card) :
    (∃ pick, Valid (system q shape) pick ∧
      (doubled (system q shape) pick).card = q.1.1.length - maximum.colors.card) ∧
    (∀ pick, Valid (system q shape) pick →
      q.1.1.length - maximum.colors.card ≤ (doubled (system q shape) pick).card) := by
  let p := system q shape
  have solves := (valid_iff_transversal shape).mpr sat
  obtain ⟨pick,valid,covered⟩ := (capacity_exact p solves maximum.colors.card).mp ⟨maximum,le_rfl⟩
  have cap (w : At q → OptionLabel) (good : Valid p w) : (used p w).card ≤ maximum.colors.card :=
    largest (ofSelection p w good.1)
  have count (w : At q → OptionLabel) (good : Valid p w) :
      q.1.1.length - (used p w).card = (doubled p w).card := by
    simpa using excess_eq_doubled p w (at_most_two_per_class shape good)
  refine ⟨⟨pick,valid,?_⟩,fun w good => ?_⟩
  · rw [← count pick valid,le_antisymm (cap pick valid) covered]
  · rw [← count w good]
    exact Nat.sub_le_sub_left (cap w good) _

theorem repair_minimum {q : Input} (shape : Shape q) (maximum : Matching (system q shape))
    (largest : ∀ m : Matching (system q shape), m.colors.card ≤ maximum.colors.card)
    {targets : Targets OptionLabel} (encoded : Encodes (system q shape) maximum targets)
    (xs : List OptionLabel) (size : xs.length = q.1.1.length)
    (valid : Valid (system q shape) (read xs size)) :
    let p := system q shape
    let out := repair p.color targets xs
    let outSize := (iterate_length p.color targets xs targets.length).trans size
    Valid p (read out outSize) ∧ (doubled p (read out outSize)).card = q.1.1.length - maximum.colors.card := by
  intro p out outSize
  obtain ⟨validOut,covers⟩ := repair_correct p maximum encoded xs size valid
  have noMore := largest (ofSelection p (read out outSize) validOut.1)
  have same : (used p (read out outSize)).card = maximum.colors.card :=
    le_antisymm noMore (Finset.card_le_card covers)
  refine ⟨validOut,?_⟩
  have count := excess_eq_doubled p (read out outSize) (at_most_two_per_class shape validOut)
  simpa [same] using count.symm

end Transversal

end CanonicalResidual.ChoiceCapacity
