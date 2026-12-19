import ResidualSemanticSupportPrivateWitnessFusionFamilySignedResolve

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 5500000
set_option maxRecDepth 22000

def templateRow (r : Nat) : Clause Nat :=
  let i := (r/4)%5
  let layer := if r < 20 then 0 else 1
  (literals i (r%4)).map fun l =>
    let v := l.1
    let j := (v-1)%5
    (if v = 0 then layer else 2+5*((i+layer*j)%5)+j,l.2)

def template : CNF Nat := (List.range 40).map templateRow

private theorem checked_rows : ∀ i : Fin 40,
    let s := names (templateRow i.val)
    s.length = 3 ∧ s.Nodup ∧ s.all (fun v => decide (v < 27)) = true ∧
      (s.filter (fun v => decide (v < 2))).length ≤ 1 ∧
      s.any (fun v => decide (2 ≤ v)) = true := by
  decide +kernel

theorem row_size (r : Nat) (inside : r < 40) : (names (templateRow r)).length = 3 :=
  (checked_rows ⟨r,inside⟩).1

theorem row_nodup (r : Nat) (inside : r < 40) : (names (templateRow r)).Nodup :=
  (checked_rows ⟨r,inside⟩).2.1

theorem row_name_bound {r v : Nat} (inside : r < 40) (seen : v ∈ names (templateRow r)) : v < 27 :=
  of_decide_eq_true (List.all_eq_true.mp (checked_rows ⟨r,inside⟩).2.2.1 _ seen)

theorem row_private {r : Nat} (inside : r < 40) : ∃ v ∈ names (templateRow r), 2 ≤ v := by
  obtain ⟨v,live,hi⟩ := List.any_eq_true.mp (checked_rows ⟨r,inside⟩).2.2.2.2
  exact ⟨v,live,of_decide_eq_true hi⟩

private theorem short_unique {s : Names} (size : s.length ≤ 1) {x y : Nat}
    (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  rcases s with _ | ⟨v,tail⟩
  · simp at hx
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    simp only [empty,List.mem_singleton] at hx hy
    exact hx.trans hy.symm

theorem row_one_hub {r x y : Nat} (inside : r < 40) (hx : x ∈ names (templateRow r))
    (hy : y ∈ names (templateRow r)) (xl : x < 2) (yl : y < 2) : x = y :=
  short_unique (checked_rows ⟨r,inside⟩).2.2.2.1
    (List.mem_filter.mpr ⟨hx,decide_eq_true xl⟩) (List.mem_filter.mpr ⟨hy,decide_eq_true yl⟩)

private theorem checked_intersections : ∀ i j : Fin 40, i ≠ j →
    ((names (templateRow i.val)).filter (names (templateRow j.val)).contains).length ≤ 1 := by
  decide +kernel

theorem separate_rows {r q x y : Nat} (hr : r < 40) (hq : q < 40) (different : r ≠ q)
    (xl : x ∈ names (templateRow r)) (xr : x ∈ names (templateRow q))
    (yl : y ∈ names (templateRow r)) (yr : y ∈ names (templateRow q)) : x = y := by
  have short := checked_intersections ⟨r,hr⟩ ⟨q,hq⟩
    (fun eq => different (congrArg Fin.val eq))
  exact short_unique short
    (List.mem_filter.mpr ⟨xl,List.contains_iff_mem.mpr xr⟩)
    (List.mem_filter.mpr ⟨yl,List.contains_iff_mem.mpr yr⟩)

theorem row_names_injective {r q : Nat} (hr : r < 40) (hq : q < 40)
    (eq : names (templateRow r) = names (templateRow q)) : r = q := by
  by_contra apart
  let s := names (templateRow r)
  have sized : s.length = 3 := row_size r hr
  have unique : s.Nodup := row_nodup r hr
  rcases hs : s with _ | ⟨x, tail⟩
  · simp [hs] at sized
  rcases tail with _ | ⟨y, tail⟩
  · simp [hs] at sized
  have left : x ∈ s := by simp [hs]
  have right : y ∈ s := by simp [hs]
  have neq : x ≠ y := fun same => (List.nodup_cons.mp (hs ▸ unique)).1 (by simp [same])
  change x ∈ names (templateRow r) at left
  change y ∈ names (templateRow r) at right
  exact neq (separate_rows hr hq apart left (eq ▸ left) right (eq ▸ right))

private theorem checked_signs : ∀ v : Fin 27, ∀ b : Bool,
    2 ≤ ((List.range 40).filter (fun r => (templateRow r).contains (v.val,b))).length := by
  decide +kernel

theorem two_sign_rows {v : Nat} (bound : v < 27) (b : Bool) :
    ∃ r q, r < 40 ∧ q < 40 ∧ r ≠ q ∧ (v,b) ∈ templateRow r ∧ (v,b) ∈ templateRow q := by
  let hits := (List.range 40).filter (fun r => (templateRow r).contains (v,b))
  have two : 2 ≤ hits.length := checked_signs ⟨v,bound⟩ b
  have unique : hits.Nodup := List.nodup_range.filter _
  rcases h : hits with _ | ⟨r,tail⟩
  · simp [h] at two
  rcases tail with _ | ⟨q,tail⟩
  · simp [h] at two
  have hr := List.mem_filter.mp (show r ∈ hits by simp [h])
  have hq := List.mem_filter.mp (show q ∈ hits by simp [h])
  refine ⟨r,q,List.mem_range.mp hr.1,List.mem_range.mp hq.1,?_,
    List.contains_iff_mem.mp hr.2,List.contains_iff_mem.mp hq.2⟩
  intro eq
  exact (List.nodup_cons.mp (h ▸ unique)).1 (by simp [eq])

private def shares (r q : Nat) : Bool :=
  (names (templateRow r)).any (names (templateRow q)).contains

private theorem checked_paths : ∀ r : Fin 40,
    (List.range 40).any (fun q => shares r.val q && shares q 0) = true := by
  decide +kernel

theorem row_path {r : Nat} (inside : r < 40) :
    ∃ q < 40, Shares (names (templateRow r)) (names (templateRow q)) ∧
      Shares (names (templateRow q)) (names (templateRow 0)) := by
  have unfold_shares (u v : Nat) : shares u v = true ↔
      Shares (names (templateRow u)) (names (templateRow v)) := by
    simp [shares,Shares,List.any_eq_true]
  obtain ⟨q,listed,both⟩ := List.any_eq_true.mp (checked_paths ⟨r,inside⟩)
  rcases Bool.and_eq_true_iff.mp both with ⟨left,right⟩
  exact ⟨q,List.mem_range.mp listed,(unfold_shares ..).mp left,(unfold_shares ..).mp right⟩

theorem zero_hub : 0 ∈ names (templateRow 0) := by decide +kernel

theorem pair_shares : 6 ∈ names (templateRow 2) ∧ 6 ∈ names (templateRow 3) := by
  decide +kernel

theorem pair_names :
    names (templateRow 2) = [2,4,6] ∧ names (templateRow 3) = [3,5,6] := by
  decide +kernel

def pattern (offset v : Nat) : Bool := ((v+offset)%5 == 2) || ((v+offset)%5 == 0)

theorem template_model : template.eval (pattern 0) = true := by decide +kernel

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled
