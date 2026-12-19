import ModThreeResidueReadouts
import ModThreePairMasksPlanePivotLift
import CslibFrontier.Foundations.Data.List.Lookup

/-! Discover Boolean pivots with two incident rows and disjoint tails.
Equal normalized tails are pooled into one readout. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout

open Peel (reads owners)
open PlanePivot (tail)
open ResiduePairs (Ban)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18500

abbrev Word := List F

def zeroRow : Row := ⟨[],0⟩

def axes (rows : System) (j : Nat) : Row × Row :=
  let os := owners rows j
  (os.headD zeroRow,os.tail.headD zeroRow)

def separate (u v : Word) : Bool := (u.zip v).all (fun z => z.1 == 0 || z.2 == 0)

def candidate (rows : System) (j : Nat) : Bool :=
  let rs := axes rows j
  let u := tail j rs.1
  let v := tail j rs.2
  ((owners rows j).length == 2) && u.any (· != 0) && v.any (· != 0) && separate u v

def pivots (n : Nat) (rows : System) : List Nat := (List.range n).filter (candidate rows)

def covered (rows : System) (js : List Nat) : Bool :=
  rows.all (fun r => (js.filter (reads r)).length == 1)

def blockList (rows : System) (js : List Nat) : List Word :=
  (js.flatMap (fun j => [tail j (axes rows j).1,tail j (axes rows j).2])).dedup

def disjoint (ws : List Word) : Bool := ws.all (fun u => ws.all (fun v => u == v || separate u v))

def endpoint (ws : List Word) (j : Nat) (r : Row) : Nat × F :=
  (ws.idxOf (tail j r),ParallelPivot.pole j r)

def packet (rows : System) (ws : List Word) (j : Nat) : Ban :=
  (endpoint ws j (axes rows j).1,endpoint ws j (axes rows j).2)

def links (rows : System) (js : List Nat) (ws : List Word) : List Ban :=
  js.map (packet rows ws)

def scan (n : Nat) (rows : System) : Option ResidueReadouts.Input :=
  let js := pivots n rows
  let ws := blockList rows js
  if covered rows js && disjoint ws then some (ws,links rows js ws) else none

def solve (n : Nat) (rows : System) : Option Bool :=
  (scan n rows).bind ResidueReadouts.solve

theorem separate_at {u v : Word} (h : separate u v = true) (i : Nat) :
    u.getD i 0 = 0 ∨ v.getD i 0 = 0 := by
  induction u generalizing v i with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      have both : (a = 0 ∨ b = 0) ∧ separate u v = true := by
        simpa [separate,Bool.and_eq_true,Bool.or_eq_true] using h
      cases i with
      | zero => exact both.1
      | succ i => exact ih both.2 i

theorem disjoint_at {ws : List Word} (d : disjoint ws = true)
    {u v : Word} (hu : u ∈ ws) (hv : v ∈ ws) (ne : u ≠ v) (i : Nat) :
    u.getD i 0 = 0 ∨ v.getD i 0 = 0 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp d u hu) v hv
  have one : (u == v) = true ∨ separate u v = true := by simpa only [Bool.or_eq_true] using check
  exact separate_at (one.resolve_left (by simpa using ne)) i

theorem axes_members {n : Nat} {rows : System} {j : Nat} (used : j ∈ pivots n rows) :
    owners rows j = [(axes rows j).1,(axes rows j).2] := by
  have seen := (List.mem_filter.mp used).2
  have len : (owners rows j).length = 2 := by
    unfold candidate at seen
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp seen).1).1).1
  match h : owners rows j with
  | [u,v] => simp [axes,h]
  | [] | [_] | _ :: _ :: _ :: _ => simp [h] at len

theorem axes_owned {n : Nat} {rows : System} {j : Nat} (used : j ∈ pivots n rows) :
    (axes rows j).1 ∈ rows ∧ reads (axes rows j).1 j = true ∧
      (axes rows j).2 ∈ rows ∧ reads (axes rows j).2 j = true := by
  have cases := axes_members used
  have first : (axes rows j).1 ∈ owners rows j := by rw [cases]; simp
  have second : (axes rows j).2 ∈ owners rows j := by rw [cases]; simp
  exact ⟨(List.mem_filter.mp first).1,(List.mem_filter.mp first).2,List.mem_filter.mp second⟩

theorem covered_exact {rows : System} {js : List Nat} (yes : covered rows js = true)
    {r : Row} (used : r ∈ rows) :
    ∃ j ∈ js,reads r j = true ∧ ∀ k ∈ js,reads r k = true → k = j := by
  have one : (js.filter (reads r)).length = 1 := beq_iff_eq.mp (List.all_eq_true.mp yes r used)
  obtain ⟨j,h⟩ := List.length_eq_one_iff.mp one
  have member : j ∈ js.filter (reads r) := by simp [h]
  refine ⟨j,(List.mem_filter.mp member).1,(List.mem_filter.mp member).2,fun k hk seen => ?_⟩
  have key : k ∈ js.filter (reads r) := List.mem_filter.mpr ⟨hk,seen⟩
  simpa [h] using key

theorem blockList_exact {rows : System} {js : List Nat} {w : Word} :
    w ∈ blockList rows js ↔
      ∃ j ∈ js,w = tail j (axes rows j).1 ∨ w = tail j (axes rows j).2 := by
  simp only [blockList,List.mem_dedup,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

theorem source_block {rows : System} {js : List Nat} {j : Nat} (live : j ∈ js) :
    tail j (axes rows j).1 ∈ blockList rows js ∧ tail j (axes rows j).2 ∈ blockList rows js :=
  ⟨blockList_exact.mpr ⟨j,live,Or.inl rfl⟩,blockList_exact.mpr ⟨j,live,Or.inr rfl⟩⟩

theorem selected_block_width {n : Nat} {rows : System} {js : List Nat} (size : Width n rows)
    (subset : js ⊆ pivots n rows) {w : Word} (used : w ∈ blockList rows js) : w.length = n := by
  obtain ⟨j,h,eq | eq⟩ := blockList_exact.mp used
  · simp [eq,tail,ParallelPivot.scaled,size _ (axes_owned (subset h)).1]
  · simp [eq,tail,ParallelPivot.scaled,size _ (axes_owned (subset h)).2.2.1]

theorem block_width {n : Nat} {rows : System} (size : Width n rows)
    {w : Word} (used : w ∈ blockList rows (pivots n rows)) : w.length = n :=
  selected_block_width size (fun _ h => h) used

theorem tail_read_zero (j k : Nat) (r : Row)
    (off : k = j ∨ reads r k = false) : (tail j r).getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases same : k = j
  · subst k
    by_cases fit : j < (ParallelPivot.scaled j r).length
    · simp [tail,fit]
    · have out : ((ParallelPivot.scaled j r).set j 0)[j]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt fit)
      simp only [tail,out,Option.getD_none]
  · have z : reads r k = false := off.resolve_left same
    have no : r.coeffs.getD k 0 = 0 := by simpa [reads] using z
    have eq : (ParallelPivot.scaled j r).getD k 0 = ParallelPivot.scale j r * r.coeffs.getD k 0 := by
      simpa only [ParallelPivot.scaled,mul_zero] using
        (List.getD_map r.coeffs 0 (fun c => ParallelPivot.scale j r * c) (n := k))
    rw [no,mul_zero] at eq
    simpa only [tail,List.getElem?_set,Ne.symm same,ite_false,← List.getD_eq_getElem?_getD] using eq

theorem block_ignores_selected {n : Nat} {rows : System} {js : List Nat}
    (subset : js ⊆ pivots n rows) (yes : covered rows js = true)
    {w : Word} (hw : w ∈ blockList rows js) {k : Nat} (hk : k ∈ js) :
    w.getD k 0 = 0 := by
  have one {r : Row} {j : Nat} (used : r ∈ rows) (hj : j ∈ js) (pivot : reads r j = true) :
      (tail j r).getD k 0 = 0 := by
    obtain ⟨only,_,_,unique⟩ := covered_exact yes used
    apply tail_read_zero
    cases h : reads r k
    · exact Or.inr rfl
    · exact Or.inl ((unique k hk h).trans (unique j hj pivot).symm)
  obtain ⟨j,h,eq | eq⟩ := blockList_exact.mp hw
  · exact eq ▸ one (axes_owned (subset h)).1 h (axes_owned (subset h)).2.1
  · exact eq ▸ one (axes_owned (subset h)).2.2.1 h (axes_owned (subset h)).2.2.2

theorem block_ignores_pivots {n : Nat} {rows : System}
    (yes : covered rows (pivots n rows) = true)
    {w : Word} (hw : w ∈ blockList rows (pivots n rows)) {k : Nat} (hk : k ∈ pivots n rows) :
    w.getD k 0 = 0 :=
  block_ignores_selected (fun _ h => h) yes hw hk

theorem scan_spec {n : Nat} {rows : System} {q : ResidueReadouts.Input} (hit : scan n rows = some q) :
    covered rows (pivots n rows) = true ∧
      disjoint (blockList rows (pivots n rows)) = true ∧
        q = (blockList rows (pivots n rows),links rows (pivots n rows) (blockList rows (pivots n rows))) := by
  unfold scan at hit
  dsimp only at hit
  split at hit
  · rename_i guard
    exact ⟨(Bool.and_eq_true_iff.mp guard).1,(Bool.and_eq_true_iff.mp guard).2,(Option.some.inj hit).symm⟩
  · simp at hit

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout
