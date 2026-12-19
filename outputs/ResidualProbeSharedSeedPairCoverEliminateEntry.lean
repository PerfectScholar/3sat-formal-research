import ResidualProbeSharedSeedPairCoverEliminate

/-! Weighted cover is the sum of vertex prices and hard edge fees. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (ports listScore score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)

def vertexPrice (table : Edges) (x : Nat) (picked : List Nat) : Nat :=
  if picked.contains x then readWeight table x else 0

def edgeFee (limit : Nat) (e : Nat × Nat) (picked : List Nat) : Nat :=
  if picked.contains e.1 || picked.contains e.2 then 0 else limit+1

def vertexTable (table : Edges) (x : Nat) : Table :=
  tableOf 1 [x] (vertexPrice table x)

def edgeTable (limit : Nat) (e : Nat × Nat) : Table :=
  tableOf 2 [e.1,e.2].dedup (edgeFee limit e)

def compile (q : WeightedQuery) : Network :=
  ((vertices q.1.1).map (vertexTable q.1.2)) ++ q.1.1.map (edgeTable q.2)

theorem read_vertex (table : Edges) (x : Nat) (picked : List Nat) :
    read picked (vertexTable table x) = vertexPrice table x picked := by
  rw [vertexTable,tableOf_read (by simp)]
  have test : (project [x] picked).contains x = picked.contains x := by
    apply Bool.eq_iff_iff.mpr
    simp [project]
  simp only [vertexPrice,test]

theorem read_edge (limit : Nat) (e : Nat × Nat) (picked : List Nat) :
    read picked (edgeTable limit e) = edgeFee limit e picked := by
  rw [edgeTable,tableOf_read ((List.dedup_sublist [e.1,e.2]).length_le.trans (by simp))]
  have test (x : Nat) (present : x ∈ [e.1,e.2]) :
      (project [e.1,e.2].dedup picked).contains x = picked.contains x := by
    apply Bool.eq_iff_iff.mpr
    simp [project,present]
  simp only [edgeFee,test e.1 (List.mem_cons_self ..),test e.2 (by simp)]

private theorem sum_vertex (table : Edges) (xs picked : List Nat) :
    (xs.map fun x => vertexPrice table x picked).sum = listScore table (project xs picked) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases found : picked.contains x <;>
      simp only [vertexPrice,project,listScore,List.filter_cons,found,Bool.false_eq_true,
        ite_false,ite_true,List.map_cons,List.sum_cons,Nat.zero_add] at ih ⊢ <;> omega

theorem compile_energy (q : WeightedQuery) (picked : List Nat) :
    energy (compile q) picked =
      listScore q.1.2 (project (vertices q.1.1) picked) +
        (q.1.1.map fun e => edgeFee q.2 e picked).sum := by
  simp only [energy,compile,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    read_vertex,read_edge,sum_vertex]

private theorem projected_subset (scope picked : List Nat) :
    (project scope picked).toFinset ⊆ picked.toFinset := by
  intro x hx
  have selected := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp selected)

private theorem selected_edge {g : Edges} {e : Nat × Nat} (he : e ∈ g) (picked : List Nat) :
    (e.1 ∈ project (vertices g) picked ↔ e.1 ∈ picked) ∧
    (e.2 ∈ project (vertices g) picked ↔ e.2 ∈ picked) := by
  have left : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  have right : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
  simp [project,left,right]

private theorem edgeFee_zero {limit : Nat} {e : Nat × Nat} {picked : List Nat} :
    edgeFee limit e picked = 0 ↔ e.1 ∈ picked ∨ e.2 ∈ picked := by
  by_cases first : e.1 ∈ picked <;> by_cases second : e.2 ∈ picked <;> simp [edgeFee,first,second]

private theorem sum_ge {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | there
    · simp
    · have prior := ih there
      simp only [List.sum_cons]
      omega

theorem compile_exact (q : WeightedQuery) : Within q.2 (compile q) ↔ weightedWithin q := by
  constructor
  · rintro ⟨picked,total⟩
    rw [compile_energy] at total
    refine ⟨(project (vertices q.1.1) picked).toFinset,?_,?_⟩
    · intro e he
      have price : edgeFee q.2 e picked ≤ (q.1.1.map fun e => edgeFee q.2 e picked).sum :=
        sum_ge (List.mem_map_of_mem he)
      have zero : edgeFee q.2 e picked = 0 := by
        by_contra nonzero
        have penalty : edgeFee q.2 e picked = q.2+1 := by
          unfold edgeFee at nonzero ⊢
          split <;> simp_all
        omega
      rcases edgeFee_zero.mp zero with first | second
      · exact .inl (List.mem_toFinset.mpr ((selected_edge he picked).1.mpr first))
      · exact .inr (List.mem_toFinset.mpr ((selected_edge he picked).2.mpr second))
    · change score q.1.2 (project (vertices q.1.1) picked).toFinset ≤ q.2
      have unique : (project (vertices q.1.1) picked).Nodup := (List.nodup_dedup _).filter _
      rw [← CoverPlateau.listScore_eq _ unique]
      omega
  · rintro ⟨s,covered,within⟩
    let picked := s.toList
    refine ⟨picked,?_⟩
    rw [compile_energy]
    have fees : (q.1.1.map fun e => edgeFee q.2 e picked).sum = 0 := by
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro k hk
      obtain ⟨e,there,rfl⟩ := List.mem_map.mp hk
      exact edgeFee_zero.mpr (by simpa [picked] using covered e there)
    have sub : (project (vertices q.1.1) picked).toFinset ⊆ s := by
      simpa [picked] using projected_subset (vertices q.1.1) picked
    have unique : (project (vertices q.1.1) picked).Nodup := (List.nodup_dedup _).filter _
    rw [fees,Nat.add_zero,CoverPlateau.listScore_eq _ unique]
    exact (Finset.sum_le_sum_of_subset sub).trans within

def run (width : Nat) (q : WeightedQuery) : Option Bool :=
  decideWithin width q.2 (compile q)

theorem run_exact {width : Nat} {q : WeightedQuery} {answer : Bool} (h : run width q = some answer) :
    answer = true ↔ weightedWithin q := (decideWithin_exact h).trans (compile_exact q)

def componentScope (g : Edges) (cut : List Nat) (f : CoverAdditive.Factor) : List Nat :=
  (ports g f.1).filter cut.contains

theorem componentScope_price (g : Edges) (cut picked : List Nat) (f : CoverAdditive.Factor) :
    CoverAdditive.factorCost g (project cut picked) f =
      CoverAdditive.factorCost g (project (componentScope g cut f) picked) f := by
  unfold CoverAdditive.factorCost CoverAdditive.forced
  congr 1
  apply List.filter_congr
  intro x _
  have same (z : Nat) (hz : z ∈ ports g f.1) : (project cut picked).contains z =
      (project (componentScope g cut f) picked).contains z := by
    apply Bool.eq_iff_iff.mpr
    simp [project,componentScope,hz,and_comm]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨z,hz,causes⟩ <;> exact ⟨z,hz,by simpa only [same z hz] using causes⟩

def componentTable (width : Nat) (g : Edges) (cut : List Nat) (f : CoverAdditive.Factor) : Table :=
  tableOf width (componentScope g cut f) (fun s => CoverAdditive.factorCost g s f)

theorem read_component {width : Nat} {g : Edges} {cut : List Nat} {f : CoverAdditive.Factor}
    (fits : (componentScope g cut f).length ≤ width) (picked : List Nat) :
    read picked (componentTable width g cut f) = CoverAdditive.factorCost g (project cut picked) f := by
  rw [componentTable,tableOf_read fits]
  exact (componentScope_price g cut picked f).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate
