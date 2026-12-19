import ResidualNAEIntegratedBarrier

/-! The fallback lists may contain extra tautologies and reordered original rows. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

def OriginalRow (edges : Hypergraph) (r : Clause Nat) : Prop :=
  ∃ e ∈ edges, ∃ b : Bool, r.toFinset = (row e b).toFinset

structure Augmented (edges : Hypergraph) (f : CNF Nat) : Prop where
  width : ∀ r ∈ f, r.length ≤ 3
  original : encode edges ⊆ f
  rows : ∀ r ∈ f, ConsequenceClosure.ValidRow r ∨ OriginalRow edges r

theorem eval_eq_of_toFinset_eq {r s : Clause Nat} (equal : r.toFinset = s.toFinset) (a : Nat → Bool) :
    r.eval a = s.eval a := by
  have same : ∀ l, l ∈ r ↔ l ∈ s := fun l => by
    rw [← List.mem_toFinset,← List.mem_toFinset,equal]
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,h,p⟩ => ⟨l,(same l).mp h,p⟩,fun ⟨l,h,p⟩ => ⟨l,(same l).mpr h,p⟩⟩

theorem original_shape {edges : Hypergraph} (size : ThreeUniform edges) {r : Clause Nat}
    (wide : r.length ≤ 3) (original : OriginalRow edges r) :
    r.length = 3 ∧ (DistinctSupports.support r).card = 3 := by
  obtain ⟨e,he,b,equal⟩ := original
  have raw : row e b ∈ encode edges := mem_encode.mpr ⟨e,he,b,rfl⟩
  have count := (shape_encode size _ raw).2
  have support : DistinctSupports.support r = DistinctSupports.support (row e b) := by
    ext v
    simp only [DistinctSupports.support_mem,← List.mem_toFinset,equal]
  rw [← support] at count
  have le : (DistinctSupports.support r).card ≤ r.length := List.toFinset_card_le _ |>.trans_eq (List.length_map ..)
  exact ⟨by omega,count⟩

theorem augmented_of_between {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) {f : CNF Nat} (includes : encode edges ⊆ f)
    (contained : f ⊆ ConsequenceClosure.closedFormula (encode edges)) : Augmented edges f := by
  have row_count (r : Clause Nat) (hr : r ∈ f) :
      r.length ≤ 3 ∧ ConsequenceClosure.Explained (encode edges) r := by
    rcases List.mem_append.mp (contained hr) with old | learned
    · exact ⟨(shape_encode size r old).1.le,ConsequenceClosure.explained_in old⟩
    · exact ⟨(ConsequenceClosure.mem_shortWords.mp
        ((ConsequenceClosure.atRound_sublist _ _).subset learned)).1,
        ConsequenceClosure.uniform_closure_explained (uniform_encode edges size)
          (extendsSmall_of_expansion edges size expand) _ r learned⟩
  refine ⟨fun r hr => (row_count r hr).1, includes,?_⟩
  intro r hr
  obtain ⟨width,known⟩ := row_count r hr
  rcases known with valid | ⟨q,hq,sub⟩
  · exact Or.inl valid
  · apply Or.inr
    have shape := uniform_encode edges size q hq
    have qSize : q.toFinset.card = 3 :=
      (List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst shape.2.1)).trans shape.1
    have qSub : q.toFinset ⊆ r.toFinset := fun _ hl => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hl))
    have same := Finset.eq_of_subset_of_card_le qSub (by
      rw [qSize]
      exact (List.toFinset_card_le _).trans width)
    obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hq
    exact ⟨e,he,b,same.symm⟩

theorem fallback_preparation_augmented {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    Augmented edges (AutarkyProfile.prepare
      (TwoLayerRecovery.step (ConsequenceClosure.closedFormula (encode edges))).dedup) := by
  obtain ⟨includes,contained⟩ := fallback_preparation_between size expand bad minimal
  exact augmented_of_between size expand includes contained

theorem original_not_valid {e : Finset Nat} (b : Bool) :
    ¬ ConsequenceClosure.ValidRow (row e b) := by
  intro valid
  obtain ⟨v,_,value⟩ := eval_row.mp (valid (fun _ => !b))
  cases b <;> contradiction

private theorem row_free_of_equal {background : (Nat → Bool) → Prop} {r q : Clause Nat}
    (equal : r.toFinset = q.toFinset) (free : LocalBinary.FreeOn background q) :
    LocalBinary.FreeOn background r := by
  intro x
  obtain ⟨a,prior,agrees⟩ := free x
  exact ⟨a,prior,fun l hl => agrees l
    (List.mem_toFinset.mp (equal ▸ List.mem_toFinset.mpr hl))⟩

private theorem class_pinned_row {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (form : Augmented edges f) (p : Nat) (b : Bool)
    (r : Clause Nat) (hr : r ∈ f) :
    (∀ a, pinnedBackground edges p b a → r.eval a = true) ∨
      LocalBinary.FreeTernary (pinnedBackground edges p b) r := by
  rcases form.rows r hr with trueRow | original
  · exact .inl fun a _ => trueRow a
  · have shape := original_shape size (form.width r hr) original
    obtain ⟨e,he,c,same⟩ := original
    by_cases incident : p ∈ e
    · left
      intro a background
      rw [eval_eq_of_toFinset_eq same]
      obtain ⟨x,hx,y,hy,pos,neg⟩ := background.2 e he incident
      cases c
      · exact eval_row.mpr ⟨y,hy,neg⟩
      · exact eval_row.mpr ⟨x,hx,pos⟩
    · exact .inr ⟨shape.1,shape.2,row_free_of_equal same (pinned_free size expand he incident b c)⟩

theorem phase_declines_augmented {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (form : Augmented edges f)
    (bad : ¬ ∃ a, Coloring edges a) (p : Nat) (b : Bool) :
    BinaryLookahead.phase f p b = none := by
  let pinned := BinaryLookahead.pin f p b
  let base := LocalBinary.start pinned
  have background : ∀ a, pinnedBackground edges p b a → base.1.eval a = true := by
    intro a h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨inPin,isBinary⟩ := List.mem_filter.mp hr
    rcases List.mem_cons.mp inPin with rfl | old
    · simpa [Clause.eval_cons,Literal.eval] using h.1
    · rcases form.rows r old with valid | original
      · exact valid a
      · have width : r.length ≤ 2 := of_decide_eq_true isBinary
        have shape := (original_shape size (form.width r old) original).1
        exact False.elim (by omega)
  have classify : ∀ r ∈ base.2, (∀ a, pinnedBackground edges p b a → r.eval a = true) ∨
      LocalBinary.FreeTernary (pinnedBackground edges p b) r := by
    intro r hr
    obtain ⟨inPin,notBinary⟩ := List.mem_filter.mp hr
    rcases List.mem_cons.mp inPin with rfl | old
    · simp [LocalBinary.isBinary] at notBinary
    · exact class_pinned_row size expand form p b r old
  obtain ⟨e,he,off⟩ := exists_nonincident size bad p
  have raw : row e true ∈ encode edges := mem_encode.mpr ⟨e,he,true,rfl⟩
  have shape := shape_encode size _ raw
  have stayed : row e true ∈ (LocalBinary.saturate pinned).2 :=
    (LocalBinary.saturation_background background classify).2.2.2 _
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (form.original raw),by simp [LocalBinary.isBinary,shape.1]⟩)
      ⟨shape.1,shape.2,pinned_free size expand he off b true⟩
  have nonempty : (LocalBinary.saturate pinned).2.isEmpty = false := by
    cases eq : (LocalBinary.saturate pinned).2.isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp eq] at stayed
      exact (List.not_mem_nil stayed).elim
  unfold BinaryLookahead.phase LocalBinary.tryBinary LocalBinary.finishBinary
  change (if (LocalBinary.saturate pinned).2.isEmpty then some _ else none) = none
  simp [nonempty]

theorem lookahead_declines_augmented {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (form : Augmented edges f)
    (bad : ¬ ∃ a, Coloring edges a) : BinaryLookahead.tryLook f = none := by
  have width : BinaryLookahead.widthTest f = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (form.width r hr))
  have none : BinaryLookahead.scan f = none := BinaryLookahead.scan_declines fun p _ => by
    simp [BinaryLookahead.tryAt,BinaryLookahead.combine,phase_declines_augmented size expand form bad]
  simp [BinaryLookahead.tryLook,width,none]

theorem common_declines_augmented {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) (bad : ¬ ∃ a, Coloring edges a) :
    CommonPivot.tryCommon f = none := by
  have no : CommonPivot.find (LocalBinary.start f).2 = none := by
    cases chosen : CommonPivot.find (LocalBinary.start f).2 with
    | none => rfl
    | some l =>
      obtain ⟨e,he,off⟩ := exists_nonincident size bad l.1
      have raw : row e true ∈ encode edges := mem_encode.mpr ⟨e,he,true,rfl⟩
      have pending : row e true ∈ (LocalBinary.start f).2 :=
        List.mem_filter.mpr ⟨form.original raw,by simp [LocalBinary.isBinary,(shape_encode size _ raw).1]⟩
      obtain ⟨q,hq,eq⟩ := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound chosen) _ pending
      exact (off (eq ▸ (mem_row.mp hq).1)).elim
  simp [CommonPivot.tryCommon,CommonPivot.tryPivot,no]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.fallback_preparation_augmented
#print axioms CanonicalResidual.NAE.lookahead_declines_augmented
#print axioms CanonicalResidual.NAE.common_declines_augmented
