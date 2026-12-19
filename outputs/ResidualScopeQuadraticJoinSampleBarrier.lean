import ResidualScopeQuadraticJoinSample

/-! Disjoint indicator fibres force every joint cell in any row-sampled quadratic hull. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word)
open ScopePairLift (fuse mergeWord names)
open ScopeAffineSamples (AffineReads)
open TableHull (expand columns coordinates liftWord)

theorem fiber_count_le_product (ns ms : Names) (xs ys : List Word) :
    (fiber ns ms xs ys).length ≤ xs.length * ys.length := by
  cases xs with
  | nil => simp [fiber]
  | cons x xs =>
    cases ys with
    | nil => simp [fiber]
    | cons y ys =>
      have fewer (vs : Names) (a : Word) (as : List Word) :
          ((basis vs (a::as)).filter (· != a)).length ≤ as.length := by
        have short : ((basis vs (a::as)).filter (· != a)).length < (basis vs (a::as)).length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨a,basis_has_head vs a as,by simp⟩
        have total := (basis_sublist vs (a::as)).length_le
        simp only [List.length_cons] at total
        omega
      rw [fiber_size]
      calc
        _ ≤ (x::xs).length + ys.length + xs.length * ys.length :=
          Nat.add_le_add_left (Nat.mul_le_mul (fewer ns x xs) (fewer ms y ys)) _
        _ = (x::xs).length * (y::ys).length := by
          simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
          omega

def unitWord (ns : Names) (i : Nat) : Word := ns.map (fun v => decide (v = i))

def indicatorTable (ns : Names) : Table := (ns,ns.map (unitWord ns))

def cell (ns ms : Names) (i j : Nat) : Word :=
  mergeWord (indicatorTable ns) (indicatorTable ms) (unitWord ns i) (unitWord ms j)

private theorem every_agrees {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns) (w z : Word) :
    ScopeConsistency.agrees (indicatorTable ns) (indicatorTable ms) w z = true :=
  (ScopeConsistency.agrees_exact ..).mpr (fun y l r => (apart y r l).elim)

theorem cell_source {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns) (w : Word) :
    w ∈ (fuse (indicatorTable ns) (indicatorTable ms)).2 ↔
      ∃ i ∈ ns, ∃ j ∈ ms, w = cell ns ms i j := by
  constructor
  · intro used
    obtain ⟨u,hu,tail⟩ := List.mem_flatMap.mp used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    exact ⟨i,hi,j,hj,rfl⟩
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hi,List.mem_map_of_mem
      (List.mem_filter.mpr ⟨List.mem_map_of_mem hj,every_agrees apart _ _⟩)⟩

theorem cell_product {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns)
    {x y : Nat} (hx : x ∈ ns) (hy : y ∈ ms) (i j : Nat) :
    interpret (value (names (indicatorTable ns) (indicatorTable ms)) (cell ns ms i j)) (pair x y) =
      (decide (x = i) && decide (y = j)) := by
  have left := (ScopePairLift.names_exact (indicatorTable ns) (indicatorTable ms) x).mpr (Or.inl hx)
  have right := (ScopePairLift.names_exact (indicatorTable ns) (indicatorTable ms) y).mpr (Or.inr hy)
  rw [cell,feature_column _ _ _ _ (TableHull.column_complete left right)]
  simp only [feature,interpret_pair,merge,indicatorTable,hx,apart y hy,ite_true,ite_false,
    unitWord,ScopePairLift.value_mapped _ _ hx,ScopePairLift.value_mapped _ _ hy]

theorem all_cells_required {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns)
    {s : Table} (scope : s.1 = names (indicatorTable ns) (indicatorTable ms))
    (subset : s.2 ⊆ (fuse (indicatorTable ns) (indicatorTable ms)).2)
    (retains : ∀ a, AffineReads (expand (fuse (indicatorTable ns) (indicatorTable ms))) a →
      AffineReads (expand s) a)
    {i j : Nat} (hi : i ∈ ns) (hj : j ∈ ms) :
    cell ns ms i j ∈ s.2 := by
  classical
  by_contra missing
  let full := fuse (indicatorTable ns) (indicatorTable ms)
  let w := cell ns ms i j
  let a := interpret (value full.1 w)
  have has : w ∈ full.2 := (cell_source apart _).mpr ⟨i,hi,j,hj,rfl⟩
  have original : AffineReads (expand full) a := by
    have lifted := ScopeAffineSamples.row_affine (t := expand full)
      (List.mem_map_of_mem (f := liftWord full.1 (coordinates full.1)) has)
    exact (ScopeAffineSamples.affineReads_congr (t := expand full)
      (fun _ seen => TableHull.value_exact full.1 w seen)).mp lifted
  let clause : AffineEquation Nat := ⟨[pair i j],false⟩
  have key : pair i j ∈ columns s.1 := TableHull.column_complete
    (scope.symm ▸ (ScopePairLift.names_exact (indicatorTable ns) (indicatorTable ms) i).mpr (Or.inl hi))
    (scope.symm ▸ (ScopePairLift.names_exact (indicatorTable ns) (indicatorTable ms) j).mpr (Or.inr hj))
  have support : clause.vars ⊆ (expand s).1 := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact key
  have zero : ∀ z ∈ (expand s).2, clause.Holds (value (expand s).1 z) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := (cell_source apart _).mp (subset hb)
    have halt : ¬ (i = x ∧ j = y) := by
      rintro ⟨rfl,rfl⟩
      exact missing hb
    have valueAt : interpret (value s.1 (cell ns ms x y)) (pair i j) = false := by
      rw [scope,cell_product apart hi hj]
      by_cases ix : i = x <;> by_cases jy : j = y <;> simp_all
    change value (columns s.1) (liftWord s.1 (coordinates s.1) (cell ns ms x y)) (pair i j) + 0 = false
    rw [TableHull.value_exact _ _ key,valueAt,add_zero]
  have impossible := ScopeAffineSamples.equation_transfer (retains a original) clause support zero
  change interpret (value (names (indicatorTable ns) (indicatorTable ms)) w) (pair i j) + 0 = false at impossible
  simp [w,cell_product apart hi hj] at impossible

theorem minimum_cells {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns) (nd : ns.Nodup) (md : ms.Nodup)
    {s : Table} (scope : s.1 = names (indicatorTable ns) (indicatorTable ms))
    (subset : s.2 ⊆ (fuse (indicatorTable ns) (indicatorTable ms)).2)
    (retains : ∀ a, AffineReads (expand (fuse (indicatorTable ns) (indicatorTable ms))) a →
      AffineReads (expand s) a) : ns.length * ms.length ≤ s.2.length := by
  classical
  let grid := ns.toFinset ×ˢ ms.toFinset
  let get (p : Nat × Nat) := cell ns ms p.1 p.2
  have different : Set.InjOn get (↑grid : Set (Nat × Nat)) := by
    intro a ha b hb same
    have pairA := Finset.mem_product.mp (show a ∈ grid from ha)
    have hi := List.mem_toFinset.mp pairA.1
    have hj := List.mem_toFinset.mp pairA.2
    have values := congrArg (fun w => interpret (value (names (indicatorTable ns) (indicatorTable ms)) w)
      (pair a.1 a.2)) same
    change _ = _ at values
    simp only [get,cell_product apart hi hj,decide_true] at values
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp values.symm
    exact Prod.ext (of_decide_eq_true one) (of_decide_eq_true two)
  have access : grid.image get ⊆ s.2.toFinset := by
    intro w hw
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp ij
    exact List.mem_toFinset.mpr
      (all_cells_required apart scope subset retains (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have bound := (Finset.card_le_card access).trans (List.toFinset_card_le s.2)
  rwa [Finset.card_image_of_injOn different,Finset.card_product,List.toFinset_card_of_nodup nd,
    List.toFinset_card_of_nodup md] at bound

theorem indicator_join_length {ns ms : Names} (apart : ∀ y ∈ ms, y ∉ ns) :
    (fuse (indicatorTable ns) (indicatorTable ms)).2.length = ns.length * ms.length := by
  have whole (w : Word) :
      (indicatorTable ms).2.filter (ScopeConsistency.agrees (indicatorTable ns) (indicatorTable ms) w)
        = (indicatorTable ms).2 :=
    List.filter_eq_self.mpr (fun z _ => every_agrees apart w z)
  simp only [fuse,List.length_flatMap,List.length_map,whole]
  simp [indicatorTable,Function.comp_def]

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
