import ResidualPhaseChoiceHellyExact

/-! Condition an arbitrary clause-choice problem using its existing binary table. -/
namespace CanonicalResidual.SemanticSupport.PinnedChoices

open Cslib.Logic.PL ProjectionWidth
open BinaryAffine (Lit summary blocked)
open BoundaryStates (Fits)

def trim (table : CNF Nat) (pins : Clause Nat) (rows : CNF Nat) : CNF Nat :=
  rows.map (List.filter (ChoicePath.live (table,pins)))

def run (table : CNF Nat) (pins : Clause Nat) (rows : CNF Nat) : Option Bool :=
  if blocked table pins then some true else ChoiceHelly.run table (trim table pins rows)

private theorem shrink {base : CNF Nat} {ls ks : List Lit} (sub : ls ⊆ ks)
    (model : ∃ a : Nat → Bool, base.eval a = true ∧ Fits a ks) :
    ∃ a : Nat → Bool, base.eval a = true ∧ Fits a ls := by
  obtain ⟨a,valid,fit⟩ := model
  exact ⟨a,valid,fun l hl => fit l (sub hl)⟩

/-- Existing compatibility among the retained witnesses survives pinning as long as each
    witness separately extends the entire pinned assignment. -/
theorem extend_selected {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {pins picks : List Lit} (pinsModel : ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins)
    (one : ∀ l ∈ picks, ∃ a : Nat → Bool, base.eval a = true ∧ Fits a (l :: pins))
    (pairs : picks.Pairwise (fun l m => ∃ a : Nat → Bool, base.eval a = true ∧ Fits a [l,m])) :
    ∃ a : Nat → Bool, base.eval a = true ∧ Fits a (picks ++ pins) := by
  induction picks with
  | nil => simpa using pinsModel
  | cons l rest ih =>
    have parts := List.pairwise_cons.mp pairs
    have later := ih (fun m hm => one m (List.mem_cons_of_mem _ hm)) parts.2
    have here := one l List.mem_cons_self
    exact ChoiceLeaf.extend_one wide later (shrink (by simp [List.subset_def]) here) (fun m used =>
      (List.mem_append.mp used).elim (parts.1 m)
        (fun hm => shrink (by simp [List.subset_def,hm]) here))

theorem live_iff {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {l : Lit} (lScope : Unate.flip l ∈ names)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names) :
    ChoicePath.live (summary base names,pins) l = true ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ Fits a (l :: pins) :=
  (Iff.of_eq (Bool.not_eq_true' _)).trans (ChoicePath.unblocked_iff wide
    (fun m seen => (List.mem_cons.mp seen).elim (fun h => h.symm ▸ lScope) (pinsScope m)))

private theorem choose_from_rows (a : Nat → Bool) {rows : CNF Nat} (model : rows.eval a = true) :
    ∃ picks : List Lit, Fits a picks ∧
      (∀ l ∈ picks, ∃ r ∈ rows, l ∈ r) ∧
      ∀ b : Nat → Bool, Fits b picks → rows.eval b = true := by
  induction rows with
  | nil => exact ⟨[],by simp [Fits],by simp,fun _ _ => rfl⟩
  | cons r later ih =>
    rw [CNF.eval_cons,Bool.and_eq_true] at model
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp model.1
    obtain ⟨more,fit,supports,works⟩ := ih model.2
    refine ⟨l::more,?_,?_,?_⟩
    · intro m hm
      exact (List.mem_cons.mp hm).elim (fun h => h.symm ▸ yes) (fit m)
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | rest
      · exact ⟨r,List.mem_cons_self,used⟩
      · obtain ⟨s,hs,hl⟩ := supports m rest
        exact ⟨s,List.mem_cons_of_mem _ hs,hl⟩
    · intro b hb
      rw [CNF.eval_cons,Bool.and_eq_true]
      exact ⟨(Clause.eval_eq_true_iff ..).mpr ⟨l,used,hb l List.mem_cons_self⟩,
        works b (fun m hm => hb m (List.mem_cons_of_mem _ hm))⟩

theorem trim_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names)
    (pinsModel : ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins) :
    ChoiceLeaf.Models base (trim (summary base names) pins rows) ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true := by
  let table := summary base names
  let q : ChoicePath.Query := (table,pins)
  constructor
  · rintro ⟨a,core,rowsTrue⟩
    obtain ⟨picks,fit,fromRows,works⟩ := choose_from_rows a rowsTrue
    have one (l : Lit) (used : l ∈ picks) : ∃ b : Nat → Bool, base.eval b = true ∧ Fits b (l::pins) := by
      obtain ⟨r,hr,hl⟩ := fromRows l used
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨before,live⟩ := List.mem_filter.mp hl
      exact (live_iff wide (scope p hp l before) pinsScope).mp live
    have pairs : picks.Pairwise (fun l m => ∃ b : Nat → Bool, base.eval b = true ∧ Fits b [l,m]) :=
      List.pairwise_iff_getElem.mpr (fun i j hi hj _ => ⟨a,core,fun l hl =>
        fit l ((List.mem_cons.mp hl).elim (fun same => same ▸ List.getElem_mem hi)
          (fun h => (List.mem_singleton.mp h) ▸ List.getElem_mem hj))⟩)
    obtain ⟨b,model,agrees⟩ := extend_selected wide pinsModel one pairs
    have trimmed := (CNF.eval_eq_true_iff ..).mp (works b (fun l hl => agrees l (List.mem_append_left _ hl)))
    refine ⟨b,model,fun l hl => agrees l (List.mem_append_right _ hl),(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have kept := trimmed (r.filter (ChoicePath.live q)) (List.mem_map_of_mem hr)
    obtain ⟨l,listed,yes⟩ := (Clause.eval_eq_true_iff ..).mp kept
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp listed).1,yes⟩
  · rintro ⟨a,core,fit,model⟩
    refine ⟨a,core,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model p hp)
    have live := (live_iff wide (scope p hp l used) pinsScope).mpr
      ⟨a,core,fun m hm => (List.mem_cons.mp hm).elim (fun h => h.symm ▸ yes) (fit m)⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨used,live⟩,yes⟩

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names) {b : Bool}
    (hit : run (summary base names) pins rows = some b) :
    b = true ↔ ¬ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true := by
  let table := summary base names
  by_cases bad : blocked table pins = true
  · have eq : b = true := by simpa [run,table,bad] using hit.symm
    exact ⟨fun _ ⟨a,valid,pinsFit,_⟩ => (BinaryAffine.summary_blocks_iff wide pinsScope).mp bad
      ⟨a,valid,pinsFit⟩,fun _ => eq⟩
  · have pinsModel := (ChoicePath.unblocked_iff wide pinsScope).mp (Bool.eq_false_iff.mpr bad)
    have saved : ChoiceLeaf.Scoped names (trim table pins rows) := by
      intro r hr l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact scope p hp l (List.mem_filter.mp hl).1
    have computed : ChoiceHelly.run table (trim table pins rows) = some b := by
      simpa [run,table,bad] using hit
    exact (ChoiceHelly.run_exact wide saved computed).trans
      (not_congr (trim_exact wide scope pinsScope pinsModel))

end CanonicalResidual.SemanticSupport.PinnedChoices
