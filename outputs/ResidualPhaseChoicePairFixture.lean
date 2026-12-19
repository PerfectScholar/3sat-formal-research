import ResidualPhaseChoicePairInput
import ResidualPhaseChoicePairNative
import ResidualPhaseChoiceLeafTable

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL
open BinaryAffine (Lit blocked)

theorem initialRelation_count (table : CNF Nat) (pool : List Choice) :
    (initialRelation table pool).length ≤ pool.length * pool.length := by
  have total (xs : List Choice) :
      (xs.flatMap (fun a => (pool.filter (fun b => ChoicePath.compatible table a.2 b.2)).map (a,·))).length ≤
        xs.length * pool.length := by
    induction xs with
    | nil => simp
    | cons a tail ih =>
      have small := List.length_filter_le (fun b : Choice => ChoicePath.compatible table a.2 b.2) pool
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      omega
  exact total pool

theorem options_count {ds : List Domain} (width : ∀ d ∈ ds, d.1.length ≤ 3) :
    (options ds).length ≤ 3 * ds.length := by
  induction ds with
  | nil => simp [options]
  | cons d tail ih =>
    have first := width d List.mem_cons_self
    have rest := ih (fun r hr => width r (List.mem_cons_of_mem _ hr))
    simp only [options,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add first rest |>.trans (le_of_eq (Nat.add_comm ..))

theorem start_relation_count (table : CNF Nat) {rows : CNF Nat} (width : ∀ r ∈ rows, r.length ≤ 3) :
    (start table rows).2.length ≤ 9 * rows.length^2 := by
  let ds := (ChoiceLeaf.trim table rows).zipIdx
  have shape (d : Domain) (hd : d ∈ ds) : d.1.length ≤ 3 := by
    have row : d.1 ∈ ChoiceLeaf.trim table rows := by
      have seen := List.mem_map_of_mem (f := Prod.fst) hd
      rw [List.zipIdx_map_fst] at seen
      exact seen
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp row
    rw [← eq]
    exact (List.length_filter_le ..).trans (width _ hr)
  have size : ds.length = rows.length := by simp [ds,ChoiceLeaf.trim]
  have bound := options_count shape
  rw [size] at bound
  exact (initialRelation_count table (options ds)).trans
    ((Nat.mul_le_mul bound bound).trans (le_of_eq (by ring)))

/-- Initialization depends only on the unary and binary feasibility tests for source options. -/
theorem start_congr {left right : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List Lit, pins.length ≤ 2 → pins ⊆ alphabet → blocked left pins = blocked right pins) :
    start left rows = start right rows := by
  have tr : ChoiceLeaf.trim left rows = ChoiceLeaf.trim right rows := List.map_congr_left (fun r hr =>
    List.filter_congr (fun l hl => by
      simp only [ChoiceLeaf.feasible,same [l] (Nat.le_succ 1) (by simpa [List.subset_def] using scope r hr hl)]))
  let ds := (ChoiceLeaf.trim right rows).zipIdx
  have letter (a : Choice) (ha : a ∈ options ds) : a.2 ∈ alphabet := by
    obtain ⟨d,hd,fromRow⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromRow
    have seen := List.mem_map_of_mem (f := Prod.fst) hd
    rw [List.zipIdx_map_fst] at seen
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp seen
    rw [← eq] at hl
    exact scope r hr (List.mem_filter.mp hl).1
  have pairs : initialRelation left (options ds) = initialRelation right (options ds) := by
    unfold initialRelation
    apply List.flatMap_congr
    intro a ha
    congr 1
    apply List.filter_congr
    intro b hb
    simp only [ChoicePath.compatible,same [a.2,b.2] le_rfl (by simp [List.subset_def,letter a ha,letter b hb])]
  unfold start
  rw [tr]
  change (ds,initialRelation left (options ds)) = (ds,initialRelation right (options ds))
  rw [pairs]

theorem run_congr {left right : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List Lit, pins.length ≤ 2 → pins ⊆ alphabet → blocked left pins = blocked right pins) :
    run left rows = run right rows := by
  rw [run,run,same [] (Nat.zero_le _) (List.nil_subset _),start_congr scope same]

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def row (x y : Nat) : Clause Nat := [(x,true),(y,true),(y,true)]
def cycleRows : CNF Nat := [row 0 1,row 2 3,row 4 5]
def forbid (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def pathBase : CNF Nat := [forbid 0 2,forbid 1 3,forbid 2 4,forbid 3 5,forbid 4 0]
def triangle : CNF Nat := ([forbid 5 1] ++ pathBase) ++ cycleRows
def repaired : CNF Nat := pathBase ++ cycleRows
private def colors : List Lit := [(0,true),(1,true),(2,true),(3,true),(4,true),(5,true)]

private theorem cycleScope : ChoiceLeaf.Within colors cycleRows := by
  have audit : cycleRows.all (fun r => r.all colors.contains) = true := by decide +kernel
  exact fun r hr l hl => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp audit r hr) l hl)

private theorem replay {f : CNF Nat} (shape : ChoicePath.remaining f = cycleRows)
    (allNeg : ∀ r ∈ BinaryAffine.binaryCore f, ∃ u v : Nat, r = [(u,false),(v,false)])
    (visible : colors.all (fun l => (BinaryAffine.boundary f).contains (Unate.flip l)) = true) :
    attempt f = run (BinaryAffine.binaryCore f) cycleRows ∧ ChoiceLeaf.attempt f = ChoiceLeaf.run (BinaryAffine.binaryCore f) cycleRows := by
  have agree (pins : List Lit) (_ : pins.length ≤ 2) (inColors : pins ⊆ colors) :
      blocked (BinaryAffine.setup f).2 pins = blocked (BinaryAffine.binaryCore f) pins := by
    apply ChoiceLeaf.negative_pairs_blocked allNeg
      (fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp visible l (inColors hl)))
    have audit : colors.all Prod.snd = true := by decide +kernel
    exact fun l hl => List.all_eq_true.mp audit l (inColors hl)
  change run (BinaryAffine.setup f).2 (ChoicePath.remaining f) = _ ∧
    ChoiceLeaf.run (BinaryAffine.setup f).2 (ChoicePath.remaining f) = _
  rw [shape]
  exact ⟨run_congr cycleScope agree,ChoiceLeaf.run_congr cycleScope agree⟩

private theorem triangle_neg : ∀ r ∈ BinaryAffine.binaryCore triangle, ∃ u v : Nat, r = [(u,false),(v,false)] := by
  intro r used
  change r ∈ [forbid 5 1,forbid 0 2,forbid 1 3,forbid 2 4,forbid 3 5,forbid 4 0] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩

private theorem repaired_neg : ∀ r ∈ BinaryAffine.binaryCore repaired, ∃ u v : Nat, r = [(u,false),(v,false)] := by
  intro r used
  change r ∈ [forbid 0 2,forbid 1 3,forbid 2 4,forbid 3 5,forbid 4 0] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩

theorem triangle_first_keeps_domains :
    (advance (start (BinaryAffine.binaryCore triangle) cycleRows)).1 = [(row 2 3,1),(row 4 5,2)] := by
  decide +kernel

theorem triangle_first_blocks_all_pairs :
    (row 2 3).all (fun a => (row 4 5).all (fun b =>
      !allowed (advance (start (BinaryAffine.binaryCore triangle) cycleRows)).2 (1,a) (2,b))) = true := by
  decide +kernel

theorem triangle_comparison : ChoiceLeaf.attempt triangle = none ∧ attempt triangle = some true := by
  have both := replay (by decide +kernel) triangle_neg (by decide +kernel)
  rw [both.1,both.2]
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem repaired_comparison : ChoiceLeaf.attempt repaired = none ∧ attempt repaired = some false := by
  have both := replay (by decide +kernel) repaired_neg (by decide +kernel)
  rw [both.1,both.2]
  exact ⟨by decide +kernel,by decide +kernel⟩

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.start_relation_count
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.triangle_comparison
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.repaired_comparison
