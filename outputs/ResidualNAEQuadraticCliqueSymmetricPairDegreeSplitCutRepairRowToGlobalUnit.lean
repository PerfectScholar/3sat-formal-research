import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairRowToGlobal

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand

open Cslib Cslib.Complexity

set_option maxHeartbeats 2200000

def unitRows {α : Type} (cap : Nat) (xs : List (α × Nat)) : List (α × Nat) :=
  xs.flatMap fun d => List.replicate (min d.2 cap) (d.1,1)

def unitNetwork (cap : Nat) (q : Network) : Network := (unitRows cap q.1,unitRows cap q.2)

def WeightBound (cap : Nat) (q : Network) : Prop :=
  (∀ d ∈ q.1, d.2 ≤ cap) ∧ ∀ w ∈ q.2, w.2 ≤ cap

private theorem unit_rows_weight {α : Type} (xs : List (α × Nat)) (cap : Nat) :
    ∀ d ∈ unitRows cap xs, d.2 = 1 := by
  intro d hd
  obtain ⟨p,_,seen⟩ := List.mem_flatMap.mp hd
  rw [(List.mem_replicate.mp seen).2]

theorem unit_network_unit (cap : Nat) (q : Network) : UnitData (unitNetwork cap q) :=
  ⟨unit_rows_weight q.1 cap,unit_rows_weight q.2 cap⟩

private theorem unit_rows_sum {α : Type} (xs : List (α × Nat)) {cap : Nat} (f : α → Bool)
    (room : ∀ d ∈ xs, d.2 ≤ cap) :
    ((unitRows cap xs).map fun d => if f d.1 then d.2 else 0).sum =
      (xs.map fun d => if f d.1 then d.2 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have tail := ih (fun d hd => room d (List.mem_cons_of_mem _ hd))
    have fit := room d List.mem_cons_self
    rw [unitRows,List.flatMap_cons,List.map_append,List.sum_append]
    simp only [unitRows] at tail
    rw [tail,Nat.min_eq_left fit]
    cases h : f d.1 <;> simp [h,List.map_replicate,List.sum_replicate]

theorem unit_network_exact {cap : Nat} {q : Network} (room : WeightBound cap q) (s : Nat → Bool) :
    mass (unitNetwork cap q).1 s = mass q.1 s ∧ capacity (unitNetwork cap q).2 s = capacity q.2 s :=
  ⟨unit_rows_sum q.1 s room.1, unit_rows_sum q.2 (fun w => s w.1 != s w.2) room.2⟩

def rowGlobalCap (n : Nat) : Nat := (2*n*n+1)*(n+1)

theorem weighted_row_bound {q : Network} {k t : Nat} (room : k ≤ q.1.length) (budget : t ≤ 2*q.1.length*q.1.length)
    (wireBound : ∀ w ∈ q.2, w.2 = 1) : WeightBound (rowGlobalCap q.1.length) (weightedRowGlobal (t+1) k q) := by
  let b := t+1
  let n := q.1.length
  let lim := rowGlobalCap n
  have first : b ≤ 2*n*n+1 := by dsimp [b,n]; omega
  have low (i : Nat) (h : i ≤ n+1) : b*i ≤ lim :=
    (Nat.mul_le_mul_right _ first).trans (Nat.mul_le_mul_left _ h)
  have one : b ≤ lim := by simpa only [Nat.mul_one] using low 1 (by omega)
  have atLeast : 1 ≤ lim := (by omega : 1 ≤ b).trans one
  constructor
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact low _ (by omega)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact low _ (by omega)
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
        exact one
  · intro w hw
    rcases List.mem_append.mp hw with left | right
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
      change p.2 ≤ lim
      rw [wireBound p hp]
      exact atLeast
    · obtain ⟨d,_,inside⟩ := List.mem_flatMap.mp right
      simp only [twinWires,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl <;> exact one

def rowGlobalUnit (p : RowInput) : Network :=
  if p.2.1 ≤ p.1.1.length then
    unitNetwork (rowGlobalCap p.1.1.length) (weightedRowGlobal (p.2.2+1) p.2.1 p.1)
  else ([],[])

def cliqueGlobalUnit (x : CliqueInstance) : Network := rowGlobalUnit (cliqueRowQuery x)

theorem clique_ready (G : Graph) : RowReady (cliqueFrame G) := by
  intro d hd
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
  exact ⟨by omega,rfl⟩

theorem clique_global_unit (x : CliqueInstance) : UnitData (cliqueGlobalUnit x) := by
  unfold cliqueGlobalUnit rowGlobalUnit
  split
  · exact unit_network_unit _ _
  · simp [UnitData]

theorem row_global_unit_exact {p : RowInput} (ready : RowReady p.1) (wire : ∀ w ∈ p.1.2, w.2 = 1)
    (b : p.2.2 ≤ 2*p.1.1.length*p.1.1.length) :
    (∃ c ≤ p.2.2, AttainsCost p.1 [0] (fun _ => false) p.2.1 c) ↔
      ∃ s : Nat → Bool, violates (rowGlobalUnit p) s := by
  by_cases room : p.2.1 ≤ p.1.1.length
  · rw [rowGlobalUnit,ite_eq_left room,weighted_row_global_exact p.1 ready _ _ room]
    have cap := weighted_row_bound room b wire
    apply exists_congr
    intro s
    have one := unit_network_exact cap s
    have two := unit_network_exact cap (fun v => !s v)
    simp only [violates,one.1,one.2,two.1]
  · simp only [rowGlobalUnit,ite_eq_right room,violates,mass,capacity,List.map_nil,List.sum_nil,
      min_self,Nat.lt_irrefl,exists_false,iff_false]
    rintro ⟨c,_,s,_,load,_⟩
    rw [ready_free p.1 ready] at load
    have total := mass_complement p.1.1 s
    rw [unit_mass_total _ (fun d hd => (ready d hd).2),load] at total
    omega

theorem clique_global_unit_exact (x : CliqueInstance) :
    x ∈ Clique ↔ ∃ s : Nat → Bool, violates (cliqueGlobalUnit x) s := by
  by_cases room : x.m ≤ (listedVertices x.graph).length
  · rw [clique_fixed_demand_iff]
    apply row_global_unit_exact (p := cliqueRowQuery x) (clique_ready x.graph) (clique_frame_unit x.graph).2
    change budget x.graph x.m ≤ 2*(cliqueFrame x.graph).1.length*(cliqueFrame x.graph).1.length
    rw [cliqueFrame,(frame_size _ _).1]
    unfold budget
    have le := Nat.mul_le_mul_left (listedVertices x.graph).length room
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans le)
  · have none : x ∉ Clique := by
      rw [clique_fixed_demand_iff]
      rintro ⟨c,_,s,_,load,_⟩
      rw [ready_free _ (clique_ready x.graph)] at load
      have total := mass_complement (cliqueFrame x.graph).1 s
      rw [unit_mass_total _ (clique_frame_unit x.graph).1,load] at total
      have size := (frame_size (listedVertices x.graph) (listedEdge x.graph)).1
      change (cliqueFrame x.graph).1.length = _ at size
      rw [size] at total
      omega
    have off : ¬ (cliqueRowQuery x).2.1 ≤ (cliqueRowQuery x).1.1.length := by
      change ¬ x.m ≤ (cliqueFrame x.graph).1.length
      simpa only [cliqueFrame,(frame_size (listedVertices x.graph) (listedEdge x.graph)).1] using room
    simp [none,cliqueGlobalUnit,rowGlobalUnit,off,violates,mass,capacity]

#print axioms unit_network_exact
#print axioms weighted_row_bound
#print axioms clique_global_unit_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand
