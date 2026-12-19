import ModThreeMixedCoordinateMasksNative
import ModThreeResidueProductDominanceNative

/-! Compact the signed names of the #1756 mixed program before using the
single-trace hybrid solver. Numeric labels are never used as dense bounds. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity
open ModThreeDense (F dot Holds)
open ModThreeDense.PairMasks (bit seed)
open ModThreeDense.MixedMasks (Problem Eligible)

set_option maxHeartbeats 9750000
set_option maxRecDepth 23000

def labels (q : Input) : List Name :=
  ((q.1.flatMap fun r => r.1.map Prod.fst) ++ q.2.vars).dedup

def coefficient (r : Equation) (v : Name) : F :=
  (r.1.map fun t => if t.1 == v then t.2 else 0).sum

def dense (vs : List Name) (r : Equation) : ModThreeDense.Row :=
  ⟨vs.map (coefficient r),r.2⟩

def problem (q : Input) : Problem :=
  let vs := labels q
  (⟨vs.length,q.1.map (dense vs)⟩,q.2.relabel vs.idxOf)

def decode (vs : List Name) (a : Nat → Bool) (v : Name) : Bool := a (vs.idxOf v)

theorem variable_affine {q : Input} {r : Equation} (hr : r ∈ q.1)
    {t : Name × F} (ht : t ∈ r.1) : t.1 ∈ labels q :=
  List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem ht⟩))

theorem variable_binary {q : Input} {v : Name} (h : v ∈ q.2.vars) : v ∈ labels q :=
  List.mem_dedup.mpr (List.mem_append_right _ h)

theorem problem_width (q : Input) : ModThreeDense.Width (problem q).1.width (problem q).1.rows := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp [problem,dense]

theorem problem_eligible (q : Input) (small : ∀ c ∈ q.2,c.length ≤ 2) :
    Eligible (problem q).1.width (problem q).2 := by
  intro c hc
  obtain ⟨row,used,rfl⟩ := List.mem_map.mp hc
  refine ⟨by simpa using small row used,?_⟩
  intro l hl
  obtain ⟨m,inside,rfl⟩ := List.mem_map.mp hl
  exact List.idxOf_lt_length_of_mem (variable_binary (CNF.mem_vars.mpr ⟨row,used,m.2,inside⟩))

private theorem dense_seed {vs : List Name} (distinct : vs.Nodup) (a : Nat → Bool) :
    seed vs.length a = vs.map (bit ∘ decode vs a) := by
  apply List.ext_getElem (by simp [seed])
  intro i hl hr
  have hit : i < vs.length := by simpa using hr
  simp only [seed,List.getElem_map,List.getElem_range,Function.comp_apply,decode]
  rw [distinct.idxOf_getElem i hit]

private theorem dot_maps {A : Type} (xs : List A) (b c : A → F) :
    dot (xs.map b) (xs.map c) = (xs.map (fun x => b x * c x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dot,ih]

private theorem swap_sums {A B : Type} (xs : List A) (ys : List B) (m : A → B → F) :
    (xs.map fun x => (ys.map (m x)).sum).sum =
      (ys.map fun y => (xs.map fun x => m x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,← List.sum_map_add]

private theorem one_label {vs : List Name} (distinct : vs.Nodup) {v : Name} (seen : v ∈ vs)
    (b : Name → Bool) (w : F) :
    (vs.map fun x => (if v == x then w else 0) * bit (b x)).sum = w * bit (b v) := by
  have reading (x : Name) :
      (if v == x then w else 0) * bit (b x) = if x = v then w * bit (b v) else 0 := by
    by_cases h : x = v
    · subst x
      simp
    · have reverse : v ≠ x := Ne.symm h
      simp [h,reverse]
  simp_rw [reading]
  rw [← List.sum_toFinset _ distinct]
  simp [seen]

theorem dense_evaluate {vs : List Name} (distinct : vs.Nodup) (r : Equation)
    (scope : ∀ t ∈ r.1,t.1 ∈ vs) (a : Nat → Bool) :
    dot (dense vs r).coeffs (seed vs.length a) = Dominance.evaluate r (decode vs a) := by
  rw [dense_seed distinct]
  change dot (vs.map (coefficient r)) (vs.map (bit ∘ decode vs a)) = _
  rw [dot_maps]
  simp only [coefficient,Function.comp_apply,← List.sum_map_mul_right]
  rw [swap_sums]
  apply congrArg List.sum
  exact List.map_congr_left fun t ht => one_label distinct (scope t ht) (decode vs a) t.2

theorem problem_sound {q : Input} (sat : ModThreeDense.MixedMasks.Sat (problem q)) :
    ∃ a : Name → Bool,Models q a := by
  obtain ⟨a,model,side⟩ := sat
  let vs := labels q
  refine ⟨decode vs a,?_,?_⟩
  · change q.2.eval (a ∘ (labels q).idxOf) = true
    change (q.2.relabel (labels q).idxOf).eval a = true at side
    rwa [CNF.eval_relabel] at side
  · intro r hr
    have h : dense vs r ∈ (problem q).1.rows := List.mem_map.mpr ⟨r,hr,rfl⟩
    exact (dense_evaluate (List.nodup_dedup _) r (fun t ht => variable_affine hr ht) a).symm.trans
      (model _ h)

theorem problem_complete {q : Input} {b : Name → Bool} (haveModel : Models q b) :
    ModThreeDense.MixedMasks.Sat (problem q) := by
  let vs := labels q
  let a (i : Nat) := b (vs.getD i (.inl 0))
  have restores (v : Name) (hv : v ∈ vs) : decode vs a v = b v := by
    unfold decode a
    have fit := List.idxOf_lt_length_of_mem hv
    rw [List.getD_eq_getElem _ _ fit,List.getElem_idxOf fit]
  refine ⟨a,?_,?_⟩
  · intro row used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have eq := dense_evaluate (List.nodup_dedup _) r (fun t ht => variable_affine hr ht) a
    have mapped : Dominance.evaluate r (decode vs a) = Dominance.evaluate r b := by
      unfold Dominance.evaluate
      refine congrArg List.sum (List.map_congr_left ?_)
      intro t ht
      rw [restores t.1 (variable_affine hr ht)]
    exact eq.trans (mapped.trans (haveModel.2 r hr))
  · rw [problem,CNF.eval_relabel]
    have same : q.2.eval (decode vs a) = q.2.eval b := by
      rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
      refine forall₂_congr fun c hc => ?_
      simp only [Clause.eval_eq_true_iff]
      exact exists_congr fun l => and_congr_right fun hl => by
        rw [restores l.1 (variable_binary (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩))]
    exact same.trans haveModel.1

theorem problem_exact (q : Input) :
    ModThreeDense.MixedMasks.Sat (problem q) ↔ ∃ a : Name → Bool,Models q a :=
  ⟨problem_sound,fun ⟨_,h⟩ => problem_complete h⟩

def solve (q : Input) : Option Bool := ModThreeDense.MixedMasks.solve (problem q)

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.solve_exact hit).trans (problem_exact q)

theorem solve_source_exact {cs : List Glue.Cell} {b : Bool} (hit : solve (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solve_exact hit).trans (Dominance.compile_exact cs)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
