import ResidualProbeSharedSeedPairCoverTriangleInteractionNative
import ResidualProbeSharedSeedPairCoverTwoPortPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open TwoPortPrices (Prices atMask)
open Cslib.Logic.PL Cslib.Complexity

abbrev Term := (Nat × Nat) × Prices
abbrev Assignment := Nat → Bool

def score (rows : List Term) (a : Assignment) : Nat :=
  (rows.map fun r => atMask r.2 (a r.1.1) (a r.1.2)).sum

def within (rows : List Term) (k : Nat) : Prop := ∃ a, score rows a ≤ k

def swapped (p : Prices) : Prices := (p.empty,p.right,p.left,p.both)

def oriented (r : Term) : Term :=
  if r.1.1 ≤ r.1.2 then r else (r.1.swap,swapped r.2)

theorem oriented_value (r : Term) (a : Assignment) :
    atMask (oriented r).2 (a (oriented r).1.1) (a (oriented r).1.2) =
      atMask r.2 (a r.1.1) (a r.1.2) := by
  by_cases order : r.1.1 ≤ r.1.2
  · simp [oriented,order]
  · cases left : a r.1.1 <;> cases right : a r.1.2 <;>
      simp [oriented,order,swapped,atMask,left,right]

def byKey (rows : List Term) (key : Nat × Nat) : List Term :=
  rows.filter fun r => r.1 == key

def sumTables (rows : List Term) : Prices :=
  ((rows.map fun r => r.2.empty).sum,(rows.map fun r => r.2.left).sum,
    (rows.map fun r => r.2.right).sum,(rows.map fun r => r.2.both).sum)

def gather (rows : List Term) (key : Nat × Nat) : Term := (key,sumTables (byKey rows key))

def merge (rows : List Term) : List Term :=
  let normalized := rows.map oriented
  ((normalized.map Prod.fst).dedup).map (gather normalized)

private theorem sum_partition {α : Type} (rows : List α) (p : α → Bool) (f : α → Nat) :
    ((rows.filter p).map f).sum+((rows.filter fun x => !p x).map f).sum = (rows.map f).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases hit : p x <;> simp only [List.filter_cons,hit,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.sum_cons] <;> omega

private theorem sum_key_groups (keys : List (Nat × Nat)) (rows : List Term) (f : Term → Nat)
    (unique : keys.Nodup) (covers : ∀ r ∈ rows, r.1 ∈ keys) :
    (keys.map fun k => ((byKey rows k).map f).sum).sum = (rows.map f).sum := by
  induction keys generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons r tail => exact False.elim (List.not_mem_nil (covers r (by simp)))
  | cons key tail ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    let rest := rows.filter fun r => !(r.1 == key)
    have keep : ∀ r ∈ rest, r.1 ∈ tail := by
      intro r hr
      obtain ⟨seen,away⟩ := List.mem_filter.mp hr
      have ne : r.1 ≠ key := by simpa using away
      exact (List.mem_cons.mp (covers r seen)).resolve_left ne
    have remove (k : Nat × Nat) (hk : k ∈ tail) : byKey rows k = byKey rest k := by
      have apart : k ≠ key := fun eq => fresh (eq ▸ hk)
      unfold byKey rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases keyEq : r.1 = k
      · simp [keyEq,apart]
      · simp [keyEq]
    have same : (tail.map fun k => ((byKey rows k).map f).sum) =
        (tail.map fun k => ((byKey rest k).map f).sum) := by
      apply List.map_congr_left
      intro k hk
      rw [remove k hk]
    simp only [List.map_cons,List.sum_cons]
    rw [same,ih rest nodup keep]
    exact sum_partition rows (fun r => r.1 == key) f

theorem gather_value (rows : List Term) (k : Nat × Nat) (a : Assignment) :
    atMask (gather rows k).2 (a k.1) (a k.2) =
      ((byKey rows k).map fun r => atMask r.2 (a r.1.1) (a r.1.2)).sum := by
  have eq (r : Term) (used : r ∈ byKey rows k) : r.1 = k := by
    simpa using (List.mem_filter.mp used).2
  have evals : ((byKey rows k).map fun r => atMask r.2 (a r.1.1) (a r.1.2)) =
      ((byKey rows k).map fun r => atMask r.2 (a k.1) (a k.2)) := by
    apply List.map_congr_left
    intro r hr
    rw [eq r hr]
  rw [evals]
  cases a k.1 <;> cases a k.2 <;> simp [gather,sumTables,atMask]

theorem merge_preserves_score (rows : List Term) (a : Assignment) : score (merge rows) a = score rows a := by
  let normalized := rows.map oriented
  let endpoints := (normalized.map Prod.fst).dedup
  let f := fun r : Term => atMask r.2 (a r.1.1) (a r.1.2)
  have group : (endpoints.map fun k => ((byKey normalized k).map f).sum).sum = (normalized.map f).sum :=
    sum_key_groups endpoints normalized f (List.nodup_dedup _) (fun r hr => List.mem_dedup.mpr (List.mem_map_of_mem hr))
  have evals : (normalized.map f) = rows.map f := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    exact oriented_value r a
  unfold score merge
  change ((endpoints.map (gather normalized)).map f).sum = (rows.map f).sum
  rw [List.map_map,← evals,← group]
  congr 1
  apply List.map_congr_left
  intro k _
  exact gather_value normalized k a

theorem merge_unique_pairs (rows : List Term) : ((merge rows).map Prod.fst).Nodup := by
  simp only [merge,List.map_map,gather,Function.comp_def]
  rw [show (fun x : Nat × Nat => x) = id from rfl,List.map_id]
  exact List.nodup_dedup _

theorem merge_length (rows : List Term) : (merge rows).length ≤ rows.length := by
  simpa [merge] using (List.dedup_sublist ((rows.map oriented).map Prod.fst)).length_le

def diagonal (p : Prices) : Nat := p.empty+p.both
def offDiagonal (p : Prices) : Nat := p.left+p.right
def Submodular (p : Prices) : Prop := diagonal p ≤ offDiagonal p

def retable (p : Prices) (x y : Bool) : Prices :=
  (atMask p x y,atMask p (!x) y,atMask p x (!y),atMask p (!x) (!y))

theorem retable_value (p : Prices) (f g x y : Bool) :
    atMask (retable p f g) x y = atMask p (Bool.xor f x) (Bool.xor g y) := by
  cases f <;> cases g <;> cases x <;> cases y <;> rfl

theorem submodular_under_flip (p : Prices) (x y : Bool) :
    Submodular (retable p x y) ↔
      if x = y then diagonal p ≤ offDiagonal p else offDiagonal p ≤ diagonal p := by
  cases x <;> cases y <;> simp [Submodular,retable,atMask,diagonal,offDiagonal,
    Prices.empty,Prices.left,Prices.right,Prices.both,Nat.add_comm]

def switch (a b : Assignment) : Assignment := fun v => Bool.xor (a v) (b v)

theorem switch_involution (a b : Assignment) : switch a (switch a b) = b := by
  funext v
  unfold switch
  cases a v <;> cases b v <;> rfl

def conditioned (a : Assignment) (r : Term) : Term := (r.1,retable r.2 (a r.1.1) (a r.1.2))

theorem conditioned_score (rows : List Term) (a b : Assignment) :
    score (rows.map (conditioned a)) b = score rows (switch a b) := by
  unfold score
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact retable_value r.2 (a r.1.1) (a r.1.2) (b r.1.1) (b r.1.2)

def Compatible (rows : List Term) (a : Assignment) : Prop :=
  ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular (conditioned a r).2

def frameRows (r : Term) : CNF Nat :=
  let u := r.1.1
  let v := r.1.2
  if u = v ∨ diagonal r.2 = offDiagonal r.2 then []
  else if offDiagonal r.2 < diagonal r.2 then [[(u,true),(v,true)],[(u,false),(v,false)]]
  else [[(u,true),(v,false)],[(u,false),(v,true)]]

def frameFormula (rows : List Term) : CNF Nat := rows.flatMap frameRows

private theorem frame_rows_exact (r : Term) (a : Assignment) :
    (frameRows r).eval a = true ↔ r.1.1 = r.1.2 ∨ Submodular (conditioned a r).2 := by
  by_cases loop : r.1.1 = r.1.2
  · simp [frameRows,loop,CNF.eval_nil]
  · by_cases neutral : diagonal r.2 = offDiagonal r.2
    · have good : Submodular (conditioned a r).2 := by
        rw [conditioned,submodular_under_flip]
        simp [neutral]
      simp [frameRows,neutral,good,CNF.eval_nil]
    · by_cases repels : offDiagonal r.2 < diagonal r.2
      all_goals
        cases u : a r.1.1 <;> cases v : a r.1.2 <;>
          simp [frameRows,loop,neutral,repels,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
            Literal.eval,conditioned,submodular_under_flip,u,v] <;> omega

theorem frame_formula_exact (rows : List Term) (a : Assignment) :
    (frameFormula rows).eval a = true ↔ Compatible rows a := by
  constructor
  · intro hit r hr
    apply (frame_rows_exact r a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp hit c (List.mem_flatMap.mpr ⟨r,hr,hc⟩)
  · intro hit
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,hr,clause⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp ((frame_rows_exact r a).mpr (hit r hr)) c clause

theorem frame_formula_width (rows : List Term) :
    ∀ c ∈ frameFormula rows, c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,part⟩ := List.mem_flatMap.mp hc
  unfold frameRows at part
  dsimp only at part
  split at part
  · simp at part
  · split at part <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at part <;>
      rcases part with rfl | rfl <;> exact le_rfl

def findFrame (rows : List Term) : Option (List Nat) :=
  let f := frameFormula rows
  if TwoSAT.solve f then some (BinaryFrameMonomials.center f) else none

theorem frame_found {rows : List Term} {flip : List Nat} (answer : findFrame rows = some flip) :
    Compatible rows flip.contains := by
  let f := frameFormula rows
  by_cases yes : TwoSAT.solve f = true
  · have eq : flip = BinaryFrameMonomials.center f := by
      simpa only [findFrame,← show f = frameFormula rows from rfl,yes,ite_true,Option.some.injEq,eq_comm] using answer
    rw [eq,BinaryFrameMonomials.center_reads]
    exact (frame_formula_exact _ _).mp (TwoSAT.eval_assignment_of_satisfiable (frame_formula_width rows)
      ((TwoSAT.solve_eq_true_iff _).mp yes).2)
  · simp [findFrame,← show f = frameFormula rows from rfl,yes] at answer

theorem frame_missing (rows : List Term) :
    findFrame rows = none ↔ ¬ ∃ a, Compatible rows a := by
  have valid : TwoSAT.solve (frameFormula rows) = true ↔ ∃ a, Compatible rows a := by
    rw [TwoSAT.solve_eq_true_iff,and_iff_right (frame_formula_width rows)]
    exact exists_congr (frame_formula_exact rows)
  by_cases yes : TwoSAT.solve (frameFormula rows) = true <;> simp [findFrame,yes,← valid]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
