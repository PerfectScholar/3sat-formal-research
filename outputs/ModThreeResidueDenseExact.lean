import ModThreeResidueDenseShape

/-! Exact transport of the packet semantics and the graph-colouring
instances to dense affine inequalities. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode

open ResiduePairs (Entry Ban)
open Peel (reads patch Accepts)
open Cslib.Complexity

set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

private theorem dot_maps (xs : List Nat) (f : Nat → F) (a : Nat → Bool) :
    dot (xs.map f) (xs.map (bit ∘ a)) = (xs.map (fun i => f i * bit (a i))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [dot,ih]

theorem dot_word {q : ResidueReadouts.Input} {v : Nat} (fit : v < q.1.length) (a : Nat → Bool) :
    dot (word q v) (seed (width q) a) = bit (a (left q v)) + bit (a (right q v)) := by
  rw [word,seed,dot_maps]
  have split : ∀ i,
      (if left q v == i || right q v == i then (1 : F) else 0) * bit (a i) =
        (if left q v == i then (1 : F) else 0) * bit (a i) +
          (if right q v == i then (1 : F) else 0) * bit (a i) := by
    intro i
    by_cases hl : left q v = i
    · have hr : right q v ≠ i := by unfold right; omega
      simp [hl,hr]
    · by_cases hr : right q v = i <;> simp [hl,hr]
  simp only [split,List.sum_map_add]
  rw [Contract.one_column _ a List.nodup_range (List.mem_range.mpr (bound_left fit)),
    Contract.one_column _ a List.nodup_range (List.mem_range.mpr (bound_right fit))]
  simp

theorem atom_exact {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q)
    (p : Entry) (scope : p.1 < q.1.length) (a : Nat → Bool) :
    value (atom q j p) (seed (width q) a) ≠ 2 ↔
      bit (a (left q p.1)) + bit (a (right q p.1)) + bit (a j) ≠ p.2 := by
  have exactRow := ParallelPivot.row_exact (atom_width q j p) (pivot_reads fit p) rfl a (a j)
  have patchEq : patch a j (a j) = a := by
    funext i
    by_cases eq : i = j <;> simp [patch,eq]
  rw [patchEq] at exactRow
  change _ ↔ dot (PlanePivot.tail j (atom q j p)) (seed (width q) a) + bit (a j) ≠
    ParallelPivot.pole j (atom q j p) at exactRow
  rwa [tail_eq fit,pole_eq fit,dot_word scope] at exactRow

private theorem supported_block {q : ResidueReadouts.Input} (good : Supported q)
    {v : Nat} (fit : v < q.1.length) : block q v = [1,1] := by
  unfold block
  rw [List.getD_eq_getElem _ _ fit]
  exact good.1 _ (List.getElem_mem _)

private theorem read_pair {q : ResidueReadouts.Input} (good : Supported q)
    {v : Nat} (fit : v < q.1.length) (bs : List Bool) :
    read q v bs = bit (bs.getD 0 false) + bit (bs.getD 1 false) := by
  rw [read,supported_block good fit]
  rcases bs with _ | ⟨a,_ | ⟨b,bs⟩⟩ <;> simp [dot,bit]

private theorem named_fit {q : ResidueReadouts.Input} (good : Supported q)
    {v : Nat} (used : v ∈ ResiduePairs.names q.2) : v < q.1.length := by
  obtain ⟨e,he,first | second⟩ := ResiduePairs.names_exact.mp used
  · exact first ▸ (good.2 e he).1
  · exact second ▸ (good.2 e he).2.1

theorem readouts_exact {q : ResidueReadouts.Input} (good : Supported q) :
    Accepts (width q) (dense q) ↔ ResidueReadouts.Satisfiable q := by
  constructor
  · rintro ⟨a,allowed⟩
    let w : Nat → List Bool := fun v => [a (left q v),a (right q v)]
    refine ⟨w,fun v hv => by simp [w,supported_block good (named_fit good hv)],?_⟩
    intro e used
    obtain ⟨j,k,l,hj,_,_,_,_,eq,_,_⟩ := jobs_three q e used
    have first : atom q j e.1 ∈ dense q := by rw [← eq]; exact dense_member.mpr ⟨j,hj,Or.inl rfl⟩
    have second : atom q j e.2 ∈ dense q := by rw [← eq]; exact dense_member.mpr ⟨j,hj,Or.inr rfl⟩
    obtain ⟨fit₁,fit₂,_⟩ := good.2 e used
    refine ⟨a j,?_,?_⟩
    · simpa [read_pair good fit₁,w] using (atom_exact hj e.1 fit₁ a).mp (allowed _ first)
    · simpa [read_pair good fit₂,w] using (atom_exact hj e.2 fit₂ a).mp (allowed _ second)
  · classical
    rintro ⟨w,_,model⟩
    let choose (i : Nat) (hi : i < count q) := Classical.choose (model (job q i) (job_mem hi))
    let a (i : Nat) : Bool :=
      if hi : i < count q then choose i hi
      else (w ((i-count q)/2)).getD ((i-count q)%2) false
    have leftBit (v : Nat) : a (left q v) = (w v).getD 0 false := by
      unfold a left
      have high : ¬count q + 2*v < count q := by omega
      have dif : count q + 2*v - count q = 2*v := by omega
      rw [dite_eq_right high,dif]
      congr 2 <;> omega
    have rightBit (v : Nat) : a (right q v) = (w v).getD 1 false := by
      unfold a right left
      have high : ¬count q + 2*v+1 < count q := by omega
      rw [dite_eq_right high]
      congr 2 <;> omega
    refine ⟨a,fun r used => ?_⟩
    obtain ⟨j,fit,rfl | rfl⟩ := dense_member.mp used
    all_goals
      obtain ⟨fit₁,fit₂,_⟩ := good.2 (job q j) (job_mem fit)
      have allowed := Classical.choose_spec (model (job q j) (job_mem fit))
      have picked : a j = choose j fit := dite_eq_left fit
    · rw [atom_exact fit _ fit₁,leftBit,rightBit,picked,← read_pair good fit₁]
      exact allowed.1
    · rw [atom_exact fit _ fit₂,leftBit,rightBit,picked,← read_pair good fit₂]
      exact allowed.2

private theorem line_order {u v : Nat} {c : F} {e : Ban} (used : e ∈ Hard.line u v c) :
    e.1.1 = u ∧ e.2.1 = v := by
  simp only [Hard.line,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp

theorem graph_supported (g : Graph) : Supported (Hard.encode g) := by
  refine ⟨Hard.encode_two_bits g,fun e used => ?_⟩
  have fit {v : Nat} (h : ResiduePairs.Mentions e v) : v < (Hard.encode g).1.length := by
    have blockEq := Hard.encode_live_blocks g v (ResiduePairs.names_exact.mpr ⟨e,used,h⟩)
    by_contra! off
    unfold block at blockEq
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none off] at blockEq
    contradiction
  refine ⟨fit (Or.inl rfl),fit (Or.inr rfl),?_⟩
  have parity {a b : Nat} {c : F} (h : e ∈ Hard.line (Hard.positive g a) (Hard.negative g b) c) :
      e.1.1 ≠ e.2.1 := by
    obtain ⟨l,r⟩ := line_order h
    rw [l,r]
    unfold Hard.negative Hard.positive
    omega
  change e ∈ Hard.links g at used
  rcases List.mem_append.mp used with first | second
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp first
    rcases List.mem_append.mp h with one | two
    · exact parity one
    · exact parity two
  · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp second
    exact parity h

def encodeGraph (g : Graph) : Nat × System := board (Hard.encode g)

theorem encodeGraph_exact (g : Graph) :
    Accepts (encodeGraph g).1 (encodeGraph g).2 ↔ g ∈ ThreeColoring :=
  (readouts_exact (graph_supported g)).trans (Hard.encode_exact g)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode
