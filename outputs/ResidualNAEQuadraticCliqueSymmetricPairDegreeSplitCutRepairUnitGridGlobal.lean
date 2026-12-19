import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGrid
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairRowToGlobal

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open FixedDemand

set_option maxHeartbeats 2600000

def owners (q : Network) : List Nat := (names q).dedup

def ports (q : Network) : List Nat :=
  q.1.map Prod.fst ++ q.2.map (fun w => w.1.1) ++ q.2.map (fun w => w.1.2)

def height (q : Network) : Nat := q.1.length+1

def width (q : Network) : Nat := ports q |>.length

def movedDemand (p : (Nat × Nat) × Nat) : Nat × Nat := (V p.1.1 0 p.2,p.1.2)

def movedWire (d w : Nat) (p : (Key × Nat) × Nat) : Key × Nat :=
  ((V p.1.1.1 0 (d+p.2),V p.1.1.2 0 (d+w+p.2)),p.1.2)

def outerDemands (q : Network) : Demands := q.1.zipIdx.map movedDemand

def outerWires (q : Network) : Wires := q.2.zipIdx.map (movedWire q.1.length q.2.length)

def innerWires (q : Network) : Wires := (owners q).flatMap fun v => gridWires v (height q) (width q)

def splitNetwork (q : Network) : Network := (outerDemands q,outerWires q++innerWires q)

def mismatch (s t : Nat → Bool) (v c : Nat) : Nat := if s (V v 0 c) != t v then 1 else 0

def demandChanges (q : Network) (s t : Nat → Bool) : Nat :=
  (q.1.zipIdx.map fun p => mismatch s t p.1.1 p.2).sum

def leftChanges (q : Network) (s t : Nat → Bool) : Nat :=
  (q.2.zipIdx.map fun p => mismatch s t p.1.1.1 (q.1.length+p.2)).sum

def rightChanges (q : Network) (s t : Nat → Bool) : Nat :=
  (q.2.zipIdx.map fun p => mismatch s t p.1.1.2 (q.1.length+q.2.length+p.2)).sum

theorem port_owner {q : Network} {v : Nat} (h : v ∈ ports q) : v ∈ owners q := by
  simp only [ports,owners,List.mem_dedup,List.mem_append,List.mem_map] at h ⊢
  rcases h with (⟨d,hd,rfl⟩ | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem hd)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)

private theorem port_sum_bound (ps vs : List Nat) (f : Nat → Nat → Nat) (start : Nat)
    (covers : ∀ p ∈ ps, p ∈ vs) :
    ((ps.zipIdx start).map fun p => f p.1 p.2).sum ≤
      (vs.map fun v => ((List.range' start ps.length).map (f v)).sum).sum := by
  induction ps generalizing start with
  | nil => simp
  | cons p ps ih =>
    have hd := covers p List.mem_cons_self
    have rem := ih (start+1) (fun v hv => covers v (List.mem_cons_of_mem _ hv))
    have front : f p start ≤ (vs.map fun v => f v start).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hd)
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,List.length_cons,List.range'_succ]
    rw [List.sum_map_add]
    exact Nat.add_le_add front rem

theorem sum_port_changes (q : Network) (s t : Nat → Bool) :
    ((ports q).zipIdx.map fun p => mismatch s t p.1 p.2).sum =
      demandChanges q s t+leftChanges q s t+rightChanges q s t := by
  simp only [ports,demandChanges,leftChanges,rightChanges,List.zipIdx_append,List.zipIdx_map,List.map_append,
    List.sum_append,List.length_map,List.length_append,List.map_map,Function.comp_def,Nat.zero_add]
  rw [List.zipIdx_eq_map_add (i := q.1.length),List.zipIdx_eq_map_add (i := q.1.length+q.2.length)]
  simp only [List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq]

theorem total_port_charge (q : Network) (s t : Nat → Bool)
    (localBound : ∀ v ∈ owners q, portChanges v (width q) s (t v) ≤ capacity (gridWires v (height q) (width q)) s) :
    demandChanges q s t+leftChanges q s t+rightChanges q s t ≤ capacity (innerWires q) s := by
  rw [← sum_port_changes,innerWires,flat_capacity]
  have one := port_sum_bound (ports q) (owners q) (mismatch s t) 0 (fun _ h => port_owner h)
  rw [← List.range_eq_range'] at one
  exact one.trans (List.sum_le_sum localBound)

private theorem zip_sum {α : Type} (xs : List α) (f : α → Nat) :
    (xs.zipIdx.map fun p => f p.1).sum = (xs.map f).sum := by
  have eq := congrArg (fun ys : List α => (ys.map f).sum) (List.zipIdx_map_fst 0 xs)
  simpa only [List.map_map,Function.comp_def] using eq

private theorem demand_bit_bound (a b : Bool) :
    (if a then 1 else 0 : Nat) ≤ (if b then 1 else 0)+(if a != b then 1 else 0) := by
  cases a <;> cases b <;> decide

private theorem wire_bit_bound (a b c d : Bool) :
    (if c != d then 1 else 0 : Nat) ≤
      (if a != b then 1 else 0)+(if a != c then 1 else 0)+(if b != d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem demand_le_rounded (q : Network) (unit : UnitData q) (s t : Nat → Bool) :
    mass (outerDemands q) s ≤ mass q.1 t+demandChanges q s t := by
  unfold outerDemands demandChanges mass
  simp only [List.map_map,Function.comp_def,movedDemand]
  rw [← zip_sum q.1 (fun d => if t d.1 then d.2 else 0),← List.sum_map_add]
  apply List.sum_le_sum
  intro p hp
  have one := unit.1 p.1 (List.fst_mem_of_mem_zipIdx hp)
  rw [one]
  exact demand_bit_bound (s (V p.1.1 0 p.2)) (t p.1.1)

private theorem mismatch_complement (s t : Nat → Bool) (v c : Nat) :
    mismatch (fun v => !s v) (fun v => !t v) v c = mismatch s t v c := by
  simp [mismatch]

private theorem demand_other_le_rounded (q : Network) (unit : UnitData q) (s t : Nat → Bool) :
    mass (outerDemands q) (fun v => !s v) ≤ mass q.1 (fun v => !t v)+demandChanges q s t := by
  simpa only [demandChanges,mismatch_complement] using
    demand_le_rounded q unit (fun v => !s v) (fun v => !t v)

private theorem wire_le_rounded (q : Network) (unit : UnitData q) (s t : Nat → Bool) :
    capacity q.2 t ≤ capacity (outerWires q) s+leftChanges q s t+rightChanges q s t := by
  unfold capacity outerWires leftChanges rightChanges
  simp only [List.map_map,Function.comp_def,movedWire]
  rw [← zip_sum q.2 (fun w => if t w.1.1 != t w.1.2 then w.2 else 0),← List.sum_map_add,← List.sum_map_add]
  apply List.sum_le_sum
  intro p hp
  have one := unit.2 p.1 (List.fst_mem_of_mem_zipIdx hp)
  rw [one]
  exact wire_bit_bound (s (V p.1.1.1 0 (q.1.length+p.2)))
    (s (V p.1.1.2 0 (q.1.length+q.2.length+p.2))) (t p.1.1.1) (t p.1.1.2)

theorem coherent_outer_mass (q : Network) (t : Nat → Bool) :
    mass (outerDemands q) (fun p => t (owner p)) = mass q.1 t := by
  unfold outerDemands mass
  simp only [List.map_map,Function.comp_def,movedDemand,V,owner_name]
  exact zip_sum q.1 (fun d => if t d.1 then d.2 else 0)

theorem coherent_outer_capacity (q : Network) (t : Nat → Bool) :
    capacity (outerWires q) (fun p => t (owner p)) = capacity q.2 t := by
  unfold outerWires capacity
  simp only [List.map_map,Function.comp_def,movedWire,V,owner_name]
  exact zip_sum q.2 (fun w => if t w.1.1 != t w.1.2 then w.2 else 0)

theorem coherent_inner_capacity (q : Network) (t : Nat → Bool) :
    capacity (innerWires q) (fun p => t (owner p)) = 0 := by
  simp [innerWires,flat_capacity,coherent_grid_zero]

private theorem outer_demand_total (q : Network) (unit : UnitData q) :
    mass (outerDemands q) (fun _ => true) = q.1.length := by
  exact (coherent_outer_mass q (fun _ => true)).trans (unit_mass_total q.1 unit.1)

theorem global_cut_rounding (q : Network) (unit : UnitData q) (s : Nat → Bool)
    (bad : violates (splitNetwork q) s) : ∃ t : Nat → Bool, violates q t := by
  have massTotal := outer_demand_total q unit
  have sums := mass_complement (outerDemands q) s
  rw [massTotal] at sums
  change capacity (outerWires q++innerWires q) s <
    min (mass (outerDemands q) s) (mass (outerDemands q) (fun v => !s v)) at bad
  rw [capacity_append,lt_min_iff] at bad
  have internal : capacity (innerWires q) s < height q := by unfold height; omega
  have localSmall (v : Nat) (found : v ∈ owners q) : capacity (gridWires v (height q) (width q)) s < height q := by
    have inside : capacity (gridWires v (height q) (width q)) s ∈
        (owners q).map (fun v => capacity (gridWires v (height q) (width q)) s) :=
      List.mem_map_of_mem found
    have below := List.single_le_sum (fun _ _ => Nat.zero_le _) _ inside
    rw [innerWires,flat_capacity] at internal
    exact below.trans_lt internal
  classical
  let t (v : Nat) := if found : v ∈ owners q then (grid_rounding (localSmall v found)).choose else false
  have charge (v : Nat) (found : v ∈ owners q) :
      portChanges v (width q) s (t v) ≤ capacity (gridWires v (height q) (width q)) s := by
    rw [show t v = (grid_rounding (localSmall v found)).choose by simp [t,found]]
    exact (grid_rounding (localSmall v found)).choose_spec
  have cost := total_port_charge q s t charge
  have a := demand_le_rounded q unit s t
  have b := demand_other_le_rounded q unit s t
  have c := wire_le_rounded q unit s t
  refine ⟨t,lt_min ?_ ?_⟩ <;> omega

theorem unit_split_exact (q : Network) (unit : UnitData q) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (splitNetwork q) s := by
  constructor
  · rintro ⟨t,bad⟩
    refine ⟨fun p => t (owner p),?_⟩
    change capacity (outerWires q++innerWires q) (fun p => t (owner p)) <
      min (mass (outerDemands q) (fun p => t (owner p)))
        (mass (outerDemands q) (fun p => !t (owner p)))
    rw [capacity_append,coherent_outer_capacity,coherent_inner_capacity,Nat.add_zero,coherent_outer_mass]
    rw [coherent_outer_mass q (fun v => !t v)]
    exact bad
  · rintro ⟨s,bad⟩
    exact global_cut_rounding q unit s bad

#print axioms total_port_charge
#print axioms global_cut_rounding
#print axioms unit_split_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
