import ResidualPhaseSubclause

namespace CanonicalResidual.PhaseSubclause

open Cslib.Logic.PL
open BinarySubclause (Entails)
open BoundedPivot (Input)
open WidthThreeProjection (short)

def patch (p : Input) (g : CNF Nat) : CNF Nat :=
  if g.all short then g else (g.map (shorten (signatures (p,g)))).dedup

def candidate (p : Input) : CNF Nat :=
  if p.1.all short then patch p (WidthThreeProjection.candidate p) else WidthThreeProjection.candidate p

private theorem in_alphabet {g : CNF Nat} {r : Clause Nat} (hr : r ∈ g) (large : short r = false) :
    r ⊆ alphabet g := by
  intro l hl
  exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [large]⟩,hl⟩)

private theorem old_entails {p : Input} {q : Clause Nat} (both0 : Entails (ContextualBinaryPivot.withFrame p false) q)
    (both1 : Entails (ContextualBinaryPivot.withFrame p true) q) {a : Nat → Bool}
    (model : (WidthThreeProjection.candidate p).eval a = true) : q.eval a = true := by
  obtain ⟨b,good⟩ := (WidthThreeProjection.candidate_exact p a).mp model
  have old : (BoundedPivot.output p).eval a = true := (BoundedPivot.output_exact p a).mpr ⟨b,good⟩
  have outside : (BoundedPivot.outsideRows p).eval a = true := by
    rw [BoundedPivot.output,CNF.eval_append,Bool.and_eq_true] at old
    exact old.1
  have base : (ContextualBinaryPivot.frame p).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun _ hr => (CNF.eval_eq_true_iff ..).mp outside _ (List.mem_filter.mp hr).1
  have localModel : (BoundedPivot.phase p b).eval a = true := by
    rw [BoundedPivot.phase,CNF.eval_restrict]
    exact (CNF.eval_eq_true_iff ..).mpr fun _ hr => (CNF.eval_eq_true_iff ..).mp good _ (List.mem_filter.mp hr).1
  have passes : (ContextualBinaryPivot.withFrame p b).eval a = true := by
    simp [ContextualBinaryPivot.withFrame,CNF.eval_append,base,localModel]
  cases b
  · exact both0 _ passes
  · exact both1 _ passes

private theorem shorten_preserves {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 3)
    {a : Nat → Bool} (model : (WidthThreeProjection.candidate p).eval a = true)
    {r : Clause Nat} (hr : r ∈ WidthThreeProjection.candidate p) :
    (shorten (signatures (p,WidthThreeProjection.candidate p)) r).eval a = true := by
  have original := (CNF.eval_eq_true_iff ..).mp model r hr
  cases small : short r with
  | true => simp [shorten,small,original]
  | false =>
    cases found : r.find? (canRemove (signatures (p,WidthThreeProjection.candidate p)) r) with
    | none => simp [shorten,small,found,original]
    | some l =>
      have test := (canRemove_exact width (in_alphabet hr small) l).mp (List.find?_some found)
      simpa [shorten,small,found] using old_entails test.2.1 test.2.2 model

theorem candidate_eval (p : Input) (a : Nat → Bool) : (candidate p).eval a = (WidthThreeProjection.candidate p).eval a := by
  let g := WidthThreeProjection.candidate p
  by_cases width : p.1.all short = true
  · have shape : ∀ r ∈ p.1, r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr)
    rw [candidate,ite_eq_left width,patch]
    by_cases allShort : g.all short = true
    · rw [ite_eq_left allShort]
    · rw [ite_eq_right allShort,WidthThreeProjection.dedup_eval,Bool.eq_iff_iff]
      constructor
      · intro ok
        refine (CNF.eval_eq_true_iff ..).mpr fun r hr => ?_
        have new := (CNF.eval_eq_true_iff ..).mp ok _ (List.mem_map_of_mem hr)
        obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp new
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,shorten_subset _ r hl,good⟩
      · intro good
        apply (CNF.eval_eq_true_iff ..).mpr
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact shorten_preserves shape good hr
  · simp [candidate,width]

theorem candidate_exact (p : Input) (a : Nat → Bool) :
    (candidate p).eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  rw [candidate_eval]
  exact WidthThreeProjection.candidate_exact p a

theorem candidate_nodup (p : Input) : (candidate p).Nodup := by
  unfold candidate patch
  split
  · split
    · exact WidthThreeProjection.candidate_nodup p
    · exact List.nodup_dedup _
  · exact WidthThreeProjection.candidate_nodup p

theorem candidate_literals (p : Input) : (candidate p).flatten ⊆ (WidthThreeProjection.candidate p).flatten := by
  intro l hl
  unfold candidate patch at hl
  split at hl
  · split at hl
    · exact hl
    · obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp hl
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
      exact List.mem_flatten.mpr ⟨s,hs,shorten_subset _ s hit⟩
  · exact hl

theorem candidate_scope (p : Input) {l : Literal Nat} (seen : l ∈ (candidate p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2 := WidthThreeProjection.candidate_scope p (candidate_literals p seen)

theorem candidate_agrees_if_accepted {p : Input} (older : WidthThreeProjection.accepts p = true) :
    candidate p = WidthThreeProjection.candidate p := by
  have allShort : (WidthThreeProjection.candidate p).all short = true := older
  simp [candidate,patch,allShort]

end CanonicalResidual.PhaseSubclause

#print axioms CanonicalResidual.PhaseSubclause.candidate_exact
