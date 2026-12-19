import ResidualChoiceCapacityNative
import ResidualChoiceCapacityTransversal

/-! Exact sharing of clause representatives with consistent signed variable choices. -/
namespace CanonicalResidual.SignedChoice

open Cslib.Logic.PL
open ChoiceCapacity (System Valid Matching used fiber)
open scoped BigOperators

set_option maxHeartbeats 1050000

abbrev RowIndex (f : CNF Nat) := Fin f.length

def system (f : CNF Nat) : System (RowIndex f) (Literal Nat) Nat where
  offers i l := l ∈ f[i.val]
  color := Prod.fst
  conflict a b := a.1 = b.1 ∧ a.2 ≠ b.2
  withinColor h := h.1

theorem selection_from_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∃ pick, Valid (system f) pick ∧ ∀ i,a (pick i).1 = (pick i).2 := by
  classical
  have atRow (i : RowIndex f) : ∃ l ∈ f[i.val],a l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ (List.getElem_mem i.isLt))
  choose pick offered truth using atRow
  exact ⟨pick,⟨offered,fun i j _ h => h.2 ((truth i).symm.trans ((congrArg a h.1).trans (truth j)))⟩,truth⟩

theorem selected_sign_agrees {f : CNF Nat} {pick : RowIndex f → Literal Nat}
    (valid : Valid (system f) pick) {i j : RowIndex f} (same : (pick i).1 = (pick j).1) :
    (pick i).2 = (pick j).2 := by
  by_cases eq : i = j
  · subst j
    rfl
  · by_contra unlike
    exact valid.2 i j eq ⟨same,unlike⟩

theorem selection_model {f : CNF Nat} {pick : RowIndex f → Literal Nat} (valid : Valid (system f) pick) :
    ∃ a : Nat → Bool, f.eval a = true ∧ ∀ i,a (pick i).1 = (pick i).2 := by
  classical
  let a (v : Nat) := if h : ∃ i : RowIndex f,(pick i).1 = v then (pick (Classical.choose h)).2 else false
  have truth (i : RowIndex f) : a (pick i).1 = (pick i).2 := by
    have found : ∃ j : RowIndex f,(pick j).1 = (pick i).1 := ⟨i,rfl⟩
    change (if h : ∃ j : RowIndex f,(pick j).1 = (pick i).1 then (pick (Classical.choose h)).2 else false)
      = (pick i).2
    rw [dite_eq_left found]
    exact selected_sign_agrees valid (Classical.choose_spec found)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,truth⟩
  intro r hr
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  let row : RowIndex f := ⟨i,hi⟩
  exact (Clause.eval_eq_true_iff ..).mpr ⟨pick row,eq ▸ valid.1 row,truth row⟩

theorem selection_iff_sat (f : CNF Nat) : (∃ pick,Valid (system f) pick) ↔ f.Satisfiable :=
  ⟨fun ⟨_,good⟩ => let ⟨a,yes,_⟩ := selection_model good; ⟨a,yes⟩,
   fun ⟨_,yes⟩ => let ⟨pick,good,_⟩ := selection_from_model yes; ⟨pick,good⟩⟩

def Largest {f : CNF Nat} (m : Matching (system f)) : Prop :=
  ∀ other : Matching (system f), other.colors.card ≤ m.colors.card

theorem matching_size {f : CNF Nat} (m : Matching (system f)) : m.colors.card ≤ f.length := by
  simpa using Fintype.card_le_of_injective m.row m.distinct

theorem maximum_exists (f : CNF Nat) : ∃ m : Matching (system f), Largest m := by
  classical
  let hasSize (n : Nat) := ∃ m : Matching (system f), m.colors.card = n
  let empty : Matching (system f) :=
    ⟨∅,fun v => (Finset.notMem_empty _ v.property).elim,fun v => (Finset.notMem_empty _ v.property).elim,
      fun v _ _ => (Finset.notMem_empty _ v.property).elim,fun v => (Finset.notMem_empty _ v.property).elim,
      fun v => (Finset.notMem_empty _ v.property).elim⟩
  have zero : hasSize 0 := ⟨empty,rfl⟩
  obtain ⟨m,eq⟩ := Nat.findGreatest_spec (P := hasSize) (Nat.zero_le f.length) zero
  refine ⟨m,fun other => ?_⟩
  rw [eq]
  exact Nat.le_findGreatest (matching_size other) ⟨other,rfl⟩

def reuse {f : CNF Nat} (pick : RowIndex f → Literal Nat) : Nat :=
  f.length - (used (system f) pick).card

def repeated {f : CNF Nat} (pick : RowIndex f → Literal Nat) : Finset Nat :=
  (used (system f) pick).filter (fun v => 2 ≤ (fiber (system f) pick v).card)

theorem reuse_floor {f : CNF Nat} {m : Matching (system f)} (largest : Largest m)
    {pick : RowIndex f → Literal Nat} (valid : Valid (system f) pick) :
    f.length - m.colors.card ≤ reuse pick :=
  Nat.sub_le_sub_left (largest (ChoiceCapacity.ofSelection (system f) pick valid.1)) _

theorem optimal_reuse {f : CNF Nat} {m : Matching (system f)} (largest : Largest m)
    (sat : f.Satisfiable) :
    ∃ pick, Valid (system f) pick ∧ used (system f) pick = m.colors ∧ reuse pick = f.length - m.colors.card := by
  obtain ⟨pick,valid⟩ := (selection_iff_sat f).mpr sat
  obtain ⟨w,good,keep⟩ := ChoiceCapacity.retain_matching_colors (system f) m valid
  have bound : (used (system f) w).card ≤ m.colors.card :=
    largest (ChoiceCapacity.ofSelection (system f) w good.1)
  have same := Finset.eq_of_subset_of_card_le keep bound
  exact ⟨w,good,same.symm,by simp [reuse,same]⟩

theorem repeated_iff_two {f : CNF Nat} {pick : RowIndex f → Literal Nat} {v : Nat} :
    v ∈ repeated pick ↔ ∃ i j, i ≠ j ∧ (pick i).1 = v ∧ (pick j).1 = v := by
  constructor
  · intro seen
    have many := (Finset.mem_filter.mp seen).2
    obtain ⟨i,hi,j,hj,apart⟩ := Finset.one_lt_card.mp many
    exact ⟨i,j,apart,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨i,j,apart,hi,hj⟩
    refine Finset.mem_filter.mpr ⟨(ChoiceCapacity.mem_used (system f)).mpr ⟨i,hi⟩,?_⟩
    apply Finset.one_lt_card.mpr
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,apart⟩

theorem repeated_size {f : CNF Nat} (pick : RowIndex f → Literal Nat) : (repeated pick).card ≤ reuse pick := by
  let p := system f
  have counts : f.length = ∑ v ∈ used p pick,(fiber p pick v).card := by
    have counted := Finset.card_eq_sum_card_image (p.color ∘ pick) (Finset.univ : Finset (RowIndex f))
    change (Finset.univ : Finset (RowIndex f)).card = ∑ v ∈ used p pick,(fiber p pick v).card at counted
    simpa only [Finset.card_univ,Fintype.card_fin] using counted
  have each (v : Nat) (live : v ∈ used p pick) :
      1 + (if 2 ≤ (fiber p pick v).card then 1 else 0) ≤ (fiber p pick v).card := by
    obtain ⟨i,marked⟩ := (ChoiceCapacity.mem_used p).mp live
    have one : 0 < (fiber p pick v).card := Finset.card_pos.mpr
      ⟨i,show i ∈ Finset.univ.filter (fun j => p.color (pick j) = v) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,marked⟩⟩
    split <;> omega
  have bound := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at bound
  simp only [Finset.sum_const,smul_eq_mul,mul_one,← counts,repeated,reuse,p] at bound ⊢
  omega

end CanonicalResidual.SignedChoice
