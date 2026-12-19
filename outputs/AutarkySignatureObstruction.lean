import AutarkySignatureBudget
import AutarkyComponentLower

/-! Independent model choices force distinct normalized conflict outcomes. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch Cslib.Logic.PL Finset

private def modelMarks (f : CNF Nat) (value : Nat → Bool) : Finset Nat :=
  f.vars.toFinset.image (fun v => rail (v, value v))

private theorem rail_inj : Function.Injective rail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ eq
  cases s <;> cases t <;> simp [rail, original, complement] at eq ⊢ <;> omega

private theorem in_modelMarks {f : CNF Nat} {value : Nat → Bool} {v : Nat} {s : Bool} :
    rail (v, s) ∈ modelMarks f value ↔ v ∈ f.vars ∧ value v = s := by
  constructor
  · intro mark
    obtain ⟨w, used, eq⟩ := Finset.mem_image.mp mark
    have pair := rail_inj eq
    have wv := congrArg Prod.fst pair
    change w = v at wv
    subst w
    exact ⟨List.mem_toFinset.mp used, congrArg Prod.snd pair⟩
  · rintro ⟨used, sign⟩
    exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr used, by rw [sign]⟩

private theorem modelMarks_subset (f : CNF Nat) (value : Nat → Bool) :
    modelMarks f value ⊆ allMarks f := by
  intro p hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  exact mem_allMarks.mpr ⟨v, List.mem_toFinset.mp hv, value v, rfl⟩

private theorem modelMarks_fixed (f : CNF Nat) (value : Nat → Bool) (model : f.eval value = true) :
    (probeRound f (modelMarks f value)).1 = modelMarks f value := by
  let marks := modelMarks f value
  have safe : Autarky (relaxedAutarky f) marks (fun _ => true) := by
    apply (relaxed_safe_iff f marks).mpr
    intro c hc _ _ _ _
    obtain ⟨w, hw, agrees⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp model c hc)
    exact ⟨w, hw, in_modelMarks.mpr ⟨CNF.mem_vars.mpr ⟨c, hc, w.2, hw⟩, agrees⟩⟩
  have closed : close f marks = marks :=
    Finset.Subset.antisymm (close_subset _ _) (close_greatest safe (Finset.Subset.refl _))
  apply fixed_of_supported f marks closed
  intro v live _
  have ⟨pos, neg⟩ := (mem_conflicts.mp live).2
  exact ((by decide : true ≠ false) ((in_modelMarks.mp pos).2.symm.trans (in_modelMarks.mp neg).2)).elim

/-- Unary and pairwise model variation force the observed variables to have
    pairwise distinct two-outcome signatures. -/
theorem signatureRank_of_pairwise_models (f : CNF Nat) (vars : Finset Nat)
    (occurring : vars ⊆ f.vars.toFinset)
    (unary : ∀ v ∈ vars, ∀ s : Bool, ∃ a : Nat → Bool, f.eval a = true ∧ a v = s)
    (pairs : ∀ v ∈ vars, ∀ w ∈ vars, v ≠ w → ∀ t : Bool,
      ∃ a : Nat → Bool, f.eval a = true ∧ a v = true ∧ a w = t) :
    vars.card ≤ signatureRank f (prepare f (allMarks f)) := by
  generalize prepared : prepare f (allMarks f) = root
  have keep (a : Nat → Bool) (sat : f.eval a = true) : modelMarks f a ⊆ root := by
    rw [← prepared]
    exact prepare_greatest f (modelMarks_fixed f a sat) (modelMarks_subset f a)
  have occurs {v : Nat} (hv : v ∈ vars) : v ∈ f.vars := List.mem_toFinset.mp (occurring hv)
  have mark (v : Nat) (hv : v ∈ vars) (s : Bool) : rail (v, s) ∈ root := by
    obtain ⟨a, sat, copy⟩ := unary v hv s
    exact keep a sat (in_modelMarks.mpr ⟨occurs hv, copy⟩)
  have active {v : Nat} (hv : v ∈ vars) : v ∈ conflicts f root :=
    mem_conflicts.mpr ⟨occurs hv, mark v hv true, mark v hv false⟩
  have distinct : Set.InjOn (splitSignature f root) (vars : Set Nat) := by
    intro v hv w hw eq
    change v ∈ vars at hv
    change w ∈ vars at hw
    by_contra different
    generalize outcomeEq : prepare f (root.erase (complement v)) = outcome
    have both (s : Bool) : rail (w, s) ∈ outcome := by
      obtain ⟨a, sat, left, right⟩ := pairs v hv w hw different s
      have fitted : modelMarks f a ⊆ root.erase (complement v) := by
        intro p hp
        refine Finset.mem_erase.mpr ⟨?_, keep a sat hp⟩
        intro same
        have negative : complement v ∈ modelMarks f a := same ▸ hp
        have other := (in_modelMarks (v := v) (s := false)).mp negative
        exact (by decide : true ≠ false) (left.symm.trans other.2)
      rw [← outcomeEq]
      exact prepare_greatest f (modelMarks_fixed f a sat) fitted
        (in_modelMarks.mpr ⟨occurs hw, right⟩)
    have present : outcome ∈ splitSignature f root v := by simp [← outcomeEq, splitSignature]
    rw [eq] at present
    simp only [splitSignature, Finset.mem_insert, Finset.mem_singleton] at present
    rcases present with keepPos | keepNeg
    · have kept : original w ∈ prepare f (root.erase (original w)) := keepPos ▸ both true
      exact (Finset.mem_erase.mp (prepare_subset f _ kept)).1 rfl
    · have kept : complement w ∈ prepare f (root.erase (complement w)) := keepNeg ▸ both false
      exact (Finset.mem_erase.mp (prepare_subset f _ kept)).1 rfl
  have sub : vars.image (splitSignature f root) ⊆ (conflicts f root).image (splitSignature f root) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (active hv)
  exact (Finset.card_image_of_injOn distinct).ge.trans (Finset.card_le_card sub)

theorem signatureRank_of_independent_models (f : CNF Nat) (vars : Finset Nat)
    (occurring : vars ⊆ f.vars.toFinset)
    (extendible : ∀ bits : Nat → Bool, ∃ a : Nat → Bool, f.eval a = true ∧ ∀ v ∈ vars, a v = bits v) :
    vars.card ≤ signatureRank f (prepare f (allMarks f)) := by
  apply signatureRank_of_pairwise_models f vars occurring
  · intro v hv s
    obtain ⟨a, sat, copy⟩ := extendible (fun _ => s)
    exact ⟨a, sat, copy v hv⟩
  · intro v hv w hw different s
    let request : Nat → Bool := fun q => if q = v then true else s
    obtain ⟨a, sat, copy⟩ := extendible request
    exact ⟨a, sat, by simpa [request] using copy v hv, by simpa [request, Ne.symm different] using copy w hw⟩

private def independentSource (n : Nat) : CNF Nat :=
  (List.range n).map (fun v => [(v, true), (v, false)])

private theorem independentSource_model (n : Nat) (a : Nat → Bool) : (independentSource n).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
  apply (Clause.eval_eq_true_iff _ _).mpr
  exact ⟨(v, a v), by cases a v <;> simp, rfl⟩

def saturatedIndependent (n : Nat) : CNF Nat := saturate (independentSource n)

theorem saturatedIndependent_signatureRank_lower (n : Nat) :
    n ≤ signatureRank (saturatedIndependent n) (prepare (saturatedIndependent n) (allMarks (saturatedIndependent n))) := by
  let source := independentSource n
  let f := saturate source
  let names := (Finset.range n).image original
  have injected : Function.Injective original := by
    intro v w same
    simp [original] at same
    omega
  have nameCount : names.card = n := by simp [names, Finset.card_image_of_injective _ injected]
  change n ≤ signatureRank f (prepare f (allMarks f))
  rw [← nameCount]
  apply signatureRank_of_independent_models f names
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    have row : [(v, true), (v, false)] ∈ source := List.mem_map.mpr ⟨v, List.mem_range.mpr (Finset.mem_range.mp hv), rfl⟩
    have relabeled : [(original v, true), (original v, false)] ∈ source.relabel original :=
      List.mem_map.mpr ⟨_, row, rfl⟩
    have present : [(original v, true), (original v, false)] ∈ f :=
      List.mem_append_left _ (List.mem_append_left _ relabeled)
    exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, present, true, by simp⟩)
  · intro bits
    let a := fun v => bits (original v)
    refine ⟨extend a true, saturate_lift source a true (independentSource_model n a), ?_⟩
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    simp [a]

/-- On the buffered obstruction, even one initial component requires nearly
    one distinct signature per prefix variable. -/
theorem buffered_signature_rank_bound (n : Nat) :
    let f := bufferedFamily n
    let root := prepare f (allMarks f)
    2 ^ n ≤ (4 * n + 15) * 2 ^ signatureRank f root := by
  let f := bufferedFamily n
  let root := prepare f (allMarks f)
  have one : liveComponents f root = {root} :=
    bufferedFamily_one_component n root (prepare_fixed f (allMarks f))
      (prepare_subset f (allMarks f)) (bufferedFamily_prepared_nonempty n)
  have isolated := componentList_singleton_of_components one
  have upper := componentExpansions_le_signaturePotential f
  change componentExpansions f ≤ mass (signaturePotential f) (componentList f root) at upper
  simp only [isolated, mass, Nat.add_zero, signaturePotential_formula] at upper
  have size : root.card ≤ 2 * n + 8 := by
    have filled : allMarks f ⊆ Finset.range (2 * n + 8) := by
      intro p hp
      obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp hp
      have bound := (bufferedFamily_occurs n v).mp occurs
      apply Finset.mem_range.mpr
      cases s <;> simp [rail, original, complement] <;> omega
    have total := Finset.card_le_card ((prepare_subset f (allMarks f)).trans filled)
    simpa using total
  change 2 ^ n ≤ (4 * n + 15) * 2 ^ signatureRank f root
  exact (bufferedFamily_componentExpansions_lower n).trans
    (upper.trans (Nat.mul_le_mul_right _ (by omega)))

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.signatureRank_of_pairwise_models
#print axioms AutarkyConflictSearch.saturatedIndependent_signatureRank_lower
#print axioms AutarkyConflictSearch.buffered_signature_rank_bound
