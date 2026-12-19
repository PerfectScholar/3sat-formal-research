import ResidualChainResourceMatching

namespace CanonicalResidual.ChainMatching.Resources

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open SemanticSupport.ChoiceMatching (at_zip read_zip Scheme verified tags discovers_scheme verified_iff)

set_option maxHeartbeats 470000

def offerPool (ds : Demands) : List ChoicePair.Choice :=
  ChoicePair.options (positiveRows ds).zipIdx

theorem attempt_has_scheme (f : CNF Nat) (ds : Demands) :
    (attempt f ds).isSome = true ↔ ∃ color, Scheme (collisionTable f) (offerPool ds) color := by
  let table := collisionTable f
  let marked := tags table (offerPool ds)
  change ((if verified table marked then some _ else none).map _).isSome = true ↔ _
  cases h : verified table marked
  · simp only [Bool.false_eq_true,ite_false,Option.map_none,Option.isSome_none,false_iff]
    rintro ⟨color,shape⟩
    exact Bool.false_ne_true (h.symm.trans (discovers_scheme shape))
  · simp only [ite_true,Option.map_some,Option.isSome_some,true_iff]
    exact ⟨SemanticSupport.ChoiceMatching.label table (offerPool ds),(verified_iff ..).mp h⟩

theorem option_index {rows : CNF Nat} {e : ChoicePair.Choice} :
    e ∈ ChoicePair.options rows.zipIdx ↔ ∃ hi : e.1 < rows.length,e.2 ∈ rows[e.1] := by
  constructor
  · intro used
    obtain ⟨d,hd,atD⟩ := List.mem_flatMap.mp used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp atD
    obtain ⟨hi,eq⟩ := read_zip hd
    exact ⟨hi,eq.symm ▸ hl⟩
  · rintro ⟨hi,used⟩
    exact ChoicePair.offer_mem (at_zip rows ⟨e.1,hi⟩) used

private theorem row_perms {ds es : Demands} (same : List.Forall₂ List.Perm ds es) :
    List.Forall₂ List.Perm (positiveRows ds) (positiveRows es) := by
  induction same with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.map _) ih

private theorem pool_same {ds es : Demands} (same : List.Forall₂ List.Perm ds es) :
    ∀ e, e ∈ offerPool ds ↔ e ∈ offerPool es := by
  have rows := row_perms same
  intro e
  simp only [offerPool,option_index]
  constructor
  · rintro ⟨h,used⟩
    have exists' := rows.length_eq ▸ h
    exact ⟨exists',(rows.get h exists').mem_iff.mp used⟩
  · rintro ⟨h,used⟩
    have exists' := rows.length_eq.symm ▸ h
    exact ⟨exists',(rows.get exists' h).mem_iff.mpr used⟩

private theorem eval_row_perms {p q : CNF Nat} (same : List.Forall₂ List.Perm p q) (a : Nat → Bool) :
    p.eval a = q.eval a := by
  induction same with
  | nil => rfl
  | @cons c d _ _ row _ ih =>
    have sameRow : c.eval a = d.eval a := by
      rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
      exact ⟨fun ⟨l,h,lives⟩ => ⟨l,row.mem_iff.mp h,lives⟩,fun ⟨l,h,lives⟩ => ⟨l,row.mem_iff.mpr h,lives⟩⟩
    rw [CNF.eval_cons,CNF.eval_cons,sameRow,ih]

theorem project_reorder {f : CNF Nat} {ds es : Demands} (same : List.Forall₂ List.Perm ds es) :
    (project f ds).Satisfiable ↔ (project f es).Satisfiable := by
  apply exists_congr
  intro a
  simp only [project,CNF.eval_append,eval_row_perms (row_perms same) a]

private theorem scheme_reorder {f : CNF Nat} {ds es : Demands} (same : List.Forall₂ List.Perm ds es) :
    (∃ color, Scheme (collisionTable f) (offerPool ds) color) ↔
      (∃ color, Scheme (collisionTable f) (offerPool es) color) := by
  apply exists_congr
  intro color
  exact ⟨fun shape a ha b hb => shape a ((pool_same same a).mpr ha) b ((pool_same same b).mpr hb),
    fun shape a ha b hb => shape a ((pool_same same a).mp ha) b ((pool_same same b).mp hb)⟩

attribute [local irreducible] attempt in
theorem attempt_reorder {f : CNF Nat} {ds es : Demands} (same : List.Forall₂ List.Perm ds es) :
    attempt f ds = attempt f es := by
  have both : (attempt f ds).isSome = (attempt f es).isSome := Bool.eq_iff_iff.mpr
    ((attempt_has_scheme ..).trans ((scheme_reorder same).trans (attempt_has_scheme ..).symm))
  cases first : attempt f ds <;> cases second : attempt f es
  · rfl
  · simp [first,second] at both
  · simp [first,second] at both
  · apply congrArg Option.some
    exact Bool.eq_iff_iff.mpr ((attempt_exact first).trans ((project_reorder same).trans (attempt_exact second).symm))

theorem recognizes_collision_classes {f : CNF Nat} {ds : Demands} {color : ChoicePair.Choice → ChoicePair.Choice}
    (rules : ∀ a ∈ offerPool ds, ∀ b ∈ offerPool ds, a.1 ≠ b.1 →
      clash (collisionTable f) a.2.1 b.2.1 = decide (color a = color b)) :
    (attempt f ds).isSome = true := by
  apply (attempt_has_scheme ..).mpr
  refine ⟨color,fun a ha b hb apart => ?_⟩
  obtain ⟨hi,atX⟩ := option_index.mp ha
  obtain ⟨hj,atY⟩ := option_index.mp hb
  have sx : a.2 = (a.2.1,true) := Prod.ext rfl (positive_sign (List.getElem_mem hi) atX)
  have sy : b.2 = (b.2.1,true) := Prod.ext rfl (positive_sign (List.getElem_mem hj) atY)
  calc
    _ = ChoicePath.compatible (collisionTable f) (a.2.1,true) (b.2.1,true) :=
      congrArg₂ (ChoicePath.compatible (collisionTable f)) sx sy
    _ = !clash (collisionTable f) a.2.1 b.2.1 := table_compatible f _ _
    _ = _ := by
      rw [rules _ ha _ hb apart]
      by_cases h : color a = color b <;> simp [h]

theorem inconsistent_classes_decline {f : CNF Nat} {ds : Demands} {i j k x y z : Nat}
    (ha : (i,x,true) ∈ offerPool ds) (hb : (j,y,true) ∈ offerPool ds)
    (hc : (k,z,true) ∈ offerPool ds) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (ab : clash (collisionTable f) x y = true) (bc : clash (collisionTable f) y z = true)
    (ac : clash (collisionTable f) x z = false) : attempt f ds = none := by
  cases result : attempt f ds with
  | none => rfl
  | some b =>
    have yes : (attempt f ds).isSome = true := by simp [result]
    obtain ⟨color,data⟩ := (attempt_has_scheme ..).mp yes
    have first := data _ ha _ hb ij
    have second := data _ hb _ hc jk
    have last := data _ ha _ hc ik
    dsimp only at first second last
    rw [table_compatible,ab] at first
    rw [table_compatible,bc] at second
    rw [table_compatible,ac] at last
    simp only [Bool.not_true,Bool.not_false,eq_comm (a := false),eq_comm (a := true),decide_eq_false_iff_not,
      decide_eq_true_eq,not_not] at first second last
    exact (last (first.trans second)).elim

end CanonicalResidual.ChainMatching.Resources
