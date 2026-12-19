import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairFixedDemandNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace UnitGrid

set_option maxHeartbeats 2100000

def gridName (v r c axis : Nat) : Nat := Nat.pair v (Nat.pair r (Nat.pair c axis))

def H (v r c : Nat) : Nat := gridName v r c 0
def V (v r c : Nat) : Nat := gridName v r c 1

def owner (p : Nat) : Nat := p.unpair.1

theorem owner_name (v r c a : Nat) : owner (gridName v r c a) = v := by
  simp [owner,gridName,Nat.unpair_pair]

theorem grid_name_inj {v r c a v' r' c' a' : Nat} :
    gridName v r c a = gridName v' r' c' a' ↔ v = v' ∧ r = r' ∧ c = c' ∧ a = a' := by
  constructor
  · intro hit
    unfold gridName at hit
    have one := congrArg Nat.unpair hit
    simp only [Nat.unpair_pair,Prod.mk.injEq] at one
    obtain ⟨hv,rest⟩ := one
    have two := congrArg Nat.unpair rest
    simp only [Nat.unpair_pair,Prod.mk.injEq] at two
    obtain ⟨hr,rest⟩ := two
    have three := congrArg Nat.unpair rest
    simp only [Nat.unpair_pair,Prod.mk.injEq] at three
    exact ⟨hv,hr,three⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

def horiz (v r width : Nat) : Wires :=
  (List.range (width-1)).map fun c => ((H v r c,H v r (c+1)),1)

def rungs (v r width : Nat) : Wires :=
  (List.range width).map fun c => ((H v r c,V v r c),1)

def rowWires (v r width : Nat) : Wires := horiz v r width ++ rungs v r width

def vert (v c height : Nat) : Wires :=
  (List.range (height-1)).map fun r => ((V v r c,V v (r+1) c),1)

def gridWires (v height width : Nat) : Wires :=
  (List.range height).flatMap (fun r => rowWires v r width) ++
  (List.range width).flatMap (fun c => vert v c height)

theorem flat_capacity {α : Type} (xs : List α) (f : α → Wires) (s : Nat → Bool) :
    capacity (xs.flatMap f) s = (xs.map fun x => capacity (f x) s).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,capacity_append,ih,List.map_cons,List.sum_cons]

theorem grid_capacity (v height width : Nat) (s : Nat → Bool) :
    capacity (gridWires v height width) s =
      ((List.range height).map fun r => capacity (rowWires v r width) s).sum+
        ((List.range width).map fun c => capacity (vert v c height) s).sum := by
  simp only [gridWires,capacity_append,flat_capacity]

private theorem unit_zero_edge {ws : Wires} {s : Nat → Bool} (zero : capacity ws s = 0)
    {a b : Nat} (hit : ((a,b),1) ∈ ws) : s a = s b := by
  have member : (if s a != s b then 1 else 0 : Nat) ∈
      ws.map (fun w => if s w.1.1 != s w.1.2 then w.2 else 0) :=
    List.mem_map_of_mem hit
  have le := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ member)
  change (if s a != s b then 1 else 0 : Nat) ≤ capacity ws s at le
  rw [zero] at le
  by_contra apart
  simp [apart] at le

private theorem constant_chain {f : Nat → Bool} {n : Nat}
    (links : ∀ j < n-1, f j = f (j+1)) (j : Nat) (inRange : j < n) : f j = f 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have step := links j (by omega)
    exact step.symm.trans (ih (by omega))

theorem clean_row_at {v r width : Nat} {s : Nat → Bool} (zero : capacity (rowWires v r width) s = 0)
    (c : Nat) (inside : c < width) : s (V v r c) = s (H v r 0) := by
  have step : ∀ j < width-1, s (H v r j) = s (H v r (j+1)) := by
    intro j hj
    apply unit_zero_edge zero
    apply List.mem_append.mpr
    exact .inl (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have joined : s (H v r c) = s (V v r c) := by
    apply unit_zero_edge zero
    apply List.mem_append.mpr
    exact .inr (List.mem_map.mpr ⟨c,List.mem_range.mpr inside,rfl⟩)
  exact joined.symm.trans (constant_chain step c inside)

theorem clean_col_at {v c height : Nat} {s : Nat → Bool} (zero : capacity (vert v c height) s = 0)
    (r : Nat) (inside : r < height) : s (V v r c) = s (V v 0 c) := by
  apply constant_chain (f := fun j => s (V v j c)) (n := height) _ r inside
  intro j hj
  apply unit_zero_edge zero
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem exists_clean_row {v height width : Nat} {s : Nat → Bool}
    (small : capacity (gridWires v height width) s < height) :
    ∃ r < height, capacity (rowWires v r width) s = 0 := by
  by_contra no
  push Not at no
  have lower : ((List.range height).map (fun _ => 1)).sum ≤
      ((List.range height).map fun r => capacity (rowWires v r width) s).sum :=
    List.sum_le_sum (fun r hr => Nat.one_le_iff_ne_zero.mpr (no r (List.mem_range.mp hr)))
  simp only [List.map_const',List.length_range,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_one] at lower
  rw [grid_capacity] at small
  omega

def portChanges (v width : Nat) (s : Nat → Bool) (b : Bool) : Nat :=
  ((List.range width).map fun c => if s (V v 0 c) != b then 1 else 0).sum

theorem clean_row_port_charge {v height width r : Nat} {s : Nat → Bool}
    (inside : r < height) (clean : capacity (rowWires v r width) s = 0) :
    portChanges v width s (s (H v r 0)) ≤ capacity (gridWires v height width) s := by
  have bound : portChanges v width s (s (H v r 0)) ≤
      ((List.range width).map fun c => capacity (vert v c height) s).sum := by
    apply List.sum_le_sum
    intro c hc
    have fit := List.mem_range.mp hc
    by_cases eq : s (V v 0 c) = s (H v r 0)
    · simp [eq]
    · have pos : capacity (vert v c height) s ≠ 0 := by
        intro zero
        exact eq ((clean_col_at zero r inside).symm.trans (clean_row_at clean c fit))
      simp [eq,Nat.one_le_iff_ne_zero.mpr pos]
  rw [grid_capacity]
  exact bound.trans (Nat.le_add_left _ _)

theorem grid_rounding {v height width : Nat} {s : Nat → Bool}
    (small : capacity (gridWires v height width) s < height) :
    ∃ b : Bool, portChanges v width s b ≤ capacity (gridWires v height width) s := by
  obtain ⟨r,inside,clean⟩ := exists_clean_row small
  exact ⟨s (H v r 0),clean_row_port_charge inside clean⟩

theorem coherent_grid_zero (v height width : Nat) (t : Nat → Bool) :
    capacity (gridWires v height width) (fun p => t (owner p)) = 0 := by
  rw [grid_capacity]
  simp only [rowWires,horiz,rungs,vert,capacity,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    H,V,owner_name,bne_self_eq_false,Bool.false_eq_true,ite_false,List.map_const',List.sum_replicate,nsmul_zero,zero_add]

#print axioms grid_name_inj
#print axioms grid_rounding
#print axioms coherent_grid_zero

end UnitGrid
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
