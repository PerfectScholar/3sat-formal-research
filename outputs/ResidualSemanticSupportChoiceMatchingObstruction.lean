import ResidualSemanticSupportChoiceMatching

namespace CanonicalResidual.SemanticSupport.ChoiceMatching.Relations

set_option maxHeartbeats 820000

abbrev Edge (compat : Choice → Choice → Bool) (a b : Choice) : Prop :=
  conflict compat a b = true

/-- A resource class must close a two-edge path across distinct rows. A
three-edge path alternating between just two rows must also close. -/
structure LocalClosure (compat : Choice → Choice → Bool) (pool : List Choice) : Prop where
  two : ∀ {a b c : Choice}, a ∈ pool → b ∈ pool → c ∈ pool →
    Edge compat a b → Edge compat b c → a.1 ≠ c.1 → Edge compat a c
  alternating : ∀ {a b c d : Choice}, a ∈ pool → b ∈ pool → c ∈ pool → d ∈ pool →
    Edge compat a b → Edge compat b c → Edge compat c d →
    a.1 = c.1 → b.1 = d.1 → Edge compat a d

inductive Obstruction (compat : Choice → Choice → Bool) (pool : List Choice) : Prop
  | two {a b c : Choice} :
    a ∈ pool → b ∈ pool → c ∈ pool → Edge compat a b → Edge compat b c →
    a.1 ≠ c.1 → ¬ Edge compat a c → Obstruction compat pool
  | alternating {a b c d : Choice} :
    a ∈ pool → b ∈ pool → c ∈ pool → d ∈ pool →
    Edge compat a b → Edge compat b c → Edge compat c d →
    a.1 = c.1 → b.1 = d.1 → ¬ Edge compat a d → Obstruction compat pool

theorem not_closed_iff_obstruction {compat : Choice → Choice → Bool} {pool : List Choice} :
    ¬ LocalClosure compat pool ↔ Obstruction compat pool := by
  classical
  constructor
  · intro notClosed
    by_contra no
    apply notClosed
    constructor
    · intro a b c ha hb hc ab bc separate
      by_contra missing
      exact no (.two ha hb hc ab bc separate missing)
    · intro a b c d ha hb hc hd ab bc cd rowsA rowsB
      by_contra missing
      exact no (.alternating ha hb hc hd ab bc cd rowsA rowsB missing)
  · intro h closed
    cases h with
    | two ha hb hc ab bc apart missing => exact missing (closed.two ha hb hc ab bc apart)
    | alternating ha hb hc hd ab bc cd rowsA rowsB missing =>
      exact missing (closed.alternating ha hb hc hd ab bc cd rowsA rowsB)

theorem edge_rows {compat : Choice → Choice → Bool} {a b : Choice}
    (h : Edge compat a b) : a.1 ≠ b.1 :=
  bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).1

theorem edge_symm {compat : Choice → Choice → Bool}
    (symm : ∀ a b, compat a b = compat b a) {a b : Choice}
    (ab : Edge compat a b) : Edge compat b a := by
  have apart := edge_rows ab
  have no := (Bool.and_eq_true_iff.mp ab).2
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart.symm,(symm a b) ▸ no⟩

private def Close (compat : Choice → Choice → Bool) (pool : List Choice) (a b : Choice) : Prop :=
  (a = b ∨ Edge compat a b) ∨ ∃ c ∈ pool, Edge compat a c ∧ Edge compat c b

private theorem close_exact (compat : Choice → Choice → Bool) (pool : List Choice) (a b : Choice) :
    near compat pool a b = true ↔ Close compat pool a b := by
  simp only [near,Close,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true]

private theorem close_of_edge {compat : Choice → Choice → Bool} {pool : List Choice}
    {a b : Choice} (ab : Edge compat a b) : Close compat pool a b := .inl (.inr ab)

private theorem close_symm {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) {a b : Choice}
    (ab : Close compat pool a b) : Close compat pool b a := by
  rcases ab with (eq | direct) | ⟨c,hc,ac,cb⟩
  · exact .inl (.inl eq.symm)
  · exact close_of_edge (edge_symm symm direct)
  · exact .inr ⟨c,hc,edge_symm symm cb,edge_symm symm ac⟩

private theorem close_two {compat : Choice → Choice → Bool} {pool : List Choice}
    {a b c : Choice} (hb : b ∈ pool) (ab : Edge compat a b) (bc : Edge compat b c) :
    Close compat pool a c := .inr ⟨b,hb,ab,bc⟩

private theorem close_step {compat : Choice → Choice → Bool} {pool : List Choice}
    (closed : LocalClosure compat pool) {a b c : Choice}
    (ha : a ∈ pool) (hb : b ∈ pool) (hc : c ∈ pool)
    (ab : Close compat pool a b) (bc : Edge compat b c) : Close compat pool a c := by
  rcases ab with (rfl | direct) | ⟨d,hd,ad,db⟩
  · exact close_of_edge bc
  · exact close_two hb direct bc
  · by_cases rowsAB : a.1 = b.1
    · have acrossAC : a.1 ≠ c.1 := fun eq => edge_rows bc (rowsAB.symm.trans eq)
      by_cases rowsDC : d.1 = c.1
      · exact close_of_edge (closed.alternating ha hd hb hc ad db bc rowsAB rowsDC)
      · have dc := closed.two hd hb hc db bc rowsDC
        exact close_of_edge (closed.two ha hd hc ad dc acrossAC)
    · exact close_two hb (closed.two ha hd hb ad db rowsAB) bc

private theorem close_trans {compat : Choice → Choice → Bool} {pool : List Choice}
    (closed : LocalClosure compat pool) {a b c : Choice}
    (ha : a ∈ pool) (hb : b ∈ pool) (hc : c ∈ pool)
    (ab : Close compat pool a b) (bc : Close compat pool b c) : Close compat pool a c := by
  rcases bc with (rfl | direct) | ⟨d,hd,bd,dc⟩
  · exact ab
  · exact close_step closed ha hb hc ab direct
  · exact close_step closed ha hd hc (close_step closed ha hb hd ab bd) dc

private theorem close_cross {compat : Choice → Choice → Bool} {pool : List Choice}
    (closed : LocalClosure compat pool) {a b : Choice}
    (ha : a ∈ pool) (hb : b ∈ pool) (apart : a.1 ≠ b.1) :
    Close compat pool a b ↔ Edge compat a b := by
  refine ⟨?_,close_of_edge⟩
  rintro ((eq | direct) | ⟨c,hc,ac,cb⟩)
  · exact (apart (congrArg Prod.fst eq)).elim
  · exact direct
  · exact closed.two ha hc hb ac cb apart

theorem local_of_scheme {compat : Choice → Choice → Bool} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme compat pool color) : LocalClosure compat pool := by
  constructor
  · intro a b c ha hb hc ab bc apart
    have first := ((conflicts_iff shape ha hb).mp ab).2
    have second := ((conflicts_iff shape hb hc).mp bc).2
    exact (conflicts_iff shape ha hc).mpr ⟨apart,first.trans second⟩
  · intro a b c d ha hb hc hd ab bc cd _ rowsBD
    have first := ((conflicts_iff shape ha hb).mp ab).2
    have second := ((conflicts_iff shape hb hc).mp bc).2
    have third := ((conflicts_iff shape hc hd).mp cd).2
    exact (conflicts_iff shape ha hd).mpr
      ⟨fun eq => edge_rows ab (eq.trans rowsBD.symm),first.trans (second.trans third)⟩

private theorem labels_eq_of_close {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) (closed : LocalClosure compat pool)
    {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool) :
    label compat pool a = label compat pool b ↔ Close compat pool a b := by
  constructor
  · intro eq
    obtain ⟨seenA,nearA⟩ := label_found (compat := compat) ha
    obtain ⟨_,nearB⟩ := label_found (compat := compat) hb
    have first := (close_exact compat pool a _).mp nearA
    have second := (close_exact compat pool b _).mp nearB
    exact close_trans closed ha seenA hb first (close_symm symm (eq.symm ▸ second))
  · intro close
    have same : pool.find? (near compat pool a) = pool.find? (near compat pool b) := by
      apply List.find?_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      rw [close_exact,close_exact]
      exact ⟨close_trans closed hb ha hx (close_symm symm close),close_trans closed ha hb hx close⟩
    simp only [label,same]
    cases result : pool.find? (near compat pool b) with
    | some _ => rfl
    | none => exact ((List.find?_eq_none.mp result) b hb (by simp [near])).elim

/-- The actual first-near-option labels are exact under the two local rules. -/
theorem local_label_scheme {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) (closed : LocalClosure compat pool) :
    Scheme compat pool (label compat pool) := by
  intro a ha b hb apart
  have exactLabels := (labels_eq_of_close symm closed ha hb).trans (close_cross closed ha hb apart)
  have conflict_iff : label compat pool a = label compat pool b ↔ compat a b = false := by
    simpa [Edge,conflict,apart] using exactLabels
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change compat a b = true ↔ ¬ label compat pool a = label compat pool b
  rw [conflict_iff]
  cases compat a b <;> simp

theorem scheme_iff_local {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) :
    (∃ color, Scheme compat pool color) ↔ LocalClosure compat pool :=
  ⟨fun ⟨_,shape⟩ => local_of_scheme shape,fun closed => ⟨_,local_label_scheme symm closed⟩⟩

/-- A failed class check has a certificate involving at most four offers. -/
theorem verified_false_iff_obstruction {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) :
    verified compat (tags compat pool) = false ↔ Obstruction compat pool := by
  have h : Scheme compat pool (label compat pool) ↔ LocalClosure compat pool :=
    ⟨local_of_scheme,local_label_scheme symm⟩
  exact Bool.eq_false_iff.trans
    ((not_congr ((verified_iff compat pool).trans h)).trans not_closed_iff_obstruction)

end CanonicalResidual.SemanticSupport.ChoiceMatching.Relations
