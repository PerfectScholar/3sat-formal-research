import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangle

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

set_option maxHeartbeats 2600000

def touches (center : Nat) (w : Key × Nat) : Bool := w.1.1 == center || w.1.2 == center

def neighbor (center : Nat) (w : Key × Nat) : Nat × Nat :=
  (if w.1.1 = center then w.1.2 else w.1.1,w.2)

def centerRows (center : Nat) (q : Network) : Demands :=
  (q.2.filter (touches center)).map (neighbor center)

def residual (center : Nat) (q : Network) : Network :=
  (q.1,q.2.filter (fun w => !touches center w))

def paddedPacket (center : Nat) (ds : Demands) : StarPacket :=
  (ds.getD 0 (center+1,0),ds.getD 1 (center+1,0),ds.getD 2 (center+1,0))

def eligible (center : Nat) (q : Network) : Bool :=
  !(q.1.any fun d => d.1 == center) &&
    decide ((centerRows center q).length ≤ 3) &&
    (centerRows center q).all (fun d => d.1 != center)

def eliminate (center : Nat) (q : Network) : Option Network :=
  if eligible center q then some (triangleNetwork (residual center q) (paddedPacket center (centerRows center q)))
  else none

theorem eligible_exact (center : Nat) (q : Network) :
    eligible center q = true ↔
      (∀ d ∈ q.1, d.1 ≠ center) ∧ (centerRows center q).length ≤ 3 ∧
        (∀ d ∈ centerRows center q, d.1 ≠ center) := by
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,bne_iff_ne,and_assoc]
  simp

private theorem touched_iff (center : Nat) (w : Key × Nat) :
    touches center w = true ↔ w.1.1 = center ∨ w.1.2 = center := by
  simp [touches]

private theorem partition_capacity (ws : Wires) (center : Nat) (s : Nat → Bool) :
    capacity ws s = capacity (ws.filter (fun w => !touches center w)) s+
      capacity (ws.filter (touches center)) s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have cap (rest : Wires) : capacity (w::rest) s =
        (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity rest s := rfl
    cases h : touches center w <;>
      simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,cap] <;> omega

private theorem oriented_capacity (ws : Wires) (center : Nat) (s : Nat → Bool) :
    capacity (ws.filter (touches center)) s =
      (((ws.filter (touches center)).map (neighbor center)).map fun d => costBit d.2 (s center) (s d.1)).sum := by
  unfold capacity
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  rcases (touched_iff center w).mp (List.mem_filter.mp hw).2 with left | right
  · simp [neighbor,costBit,left]
  · by_cases first : w.1.1 = center
    · simp [neighbor,costBit,first]
    · simp [neighbor,costBit,first,right,bne_comm]

private theorem paddle_capacity (ds : Demands) (center : Nat) (s : Nat → Bool) (room : ds.length ≤ 3) :
    capacity (starWires center (paddedPacket center ds)) s =
      (ds.map fun d => costBit d.2 (s center) (s d.1)).sum := by
  cases ds with
  | nil => simp [starWires,paddedPacket,capacity]
  | cons a ds =>
    cases ds with
    | nil => simp [starWires,paddedPacket,capacity,costBit]
    | cons b ds =>
      cases ds with
      | nil => simp [starWires,paddedPacket,capacity,costBit]
      | cons c ds =>
        have empty : ds = [] := by
          cases ds with
          | nil => rfl
          | cons d ds => simp at room; omega
        subst ds
        simp [starWires,paddedPacket,capacity,costBit]

theorem center_capacity_exact {q : Network} {center : Nat} (room : (centerRows center q).length ≤ 3)
    (s : Nat → Bool) :
    capacity q.2 s =
      capacity (starNetwork (residual center q) center (paddedPacket center (centerRows center q))).2 s := by
  rw [partition_capacity q.2 center s,oriented_capacity]
  change capacity (residual center q).2 s+
      ((centerRows center q).map fun d => costBit d.2 (s center) (s d.1)).sum =
      capacity ((residual center q).2++starWires center (paddedPacket center (centerRows center q))) s
  rw [capacity_append,paddle_capacity _ _ _ room]

private theorem padded_away {center : Nat} {ds : Demands} (away : ∀ d ∈ ds, d.1 ≠ center) (i : Nat) :
    (ds.getD i (center+1,0)).1 ≠ center := by
  by_cases room : i < ds.length
  · rw [List.getD_eq_getElem _ _ room]
    exact away _ (List.getElem_mem room)
  · have eq : ds.getD i (center+1,0) = (center+1,0) := by
      apply List.getD_eq_default
      omega
    rw [eq]
    omega

theorem eligible_ready {q : Network} {center : Nat} (check : eligible center q = true) :
    StarReady (residual center q) center (paddedPacket center (centerRows center q)) := by
  obtain ⟨noDemand,_,away⟩ := (eligible_exact center q).mp check
  refine ⟨?_,Ne.symm (padded_away away 0),Ne.symm (padded_away away 1),Ne.symm (padded_away away 2)⟩
  intro h
  rcases List.mem_append.mp h with load | wire
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp load
    exact noDemand d hd eq
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp wire
    have off := (List.mem_filter.mp hw).2
    have on := (touched_iff center w).mpr (by simpa [eq_comm] using used)
    simp [on] at off

theorem eliminate_exact {q out : Network} {center : Nat} (hit : eliminate center q = some out) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates out s := by
  have check : eligible center q = true := by
    cases h : eligible center q
    · simp [eliminate,h] at hit
    · rfl
  have fit := ((eligible_exact center q).mp check).2.1
  have eq : triangleNetwork (residual center q) (paddedPacket center (centerRows center q)) = out := by
    simpa [eliminate,check] using hit
  rw [← eq,← triangle_reduction_exact (eligible_ready check)]
  apply exists_congr
  intro s
  change capacity q.2 s < min (mass q.1 s) (mass q.1 (fun v => !s v)) ↔
    capacity (starNetwork (residual center q) center (paddedPacket center (centerRows center q))).2 s <
      min (mass q.1 s) (mass q.1 (fun v => !s v))
  rw [center_capacity_exact fit]

theorem eliminate_no_rows {q : Network} {center : Nat} :
    eliminate center q = none ↔ eligible center q = false := by
  cases h : eligible center q <;> simp [eliminate,h]

#print axioms eligible_exact
#print axioms eliminate_exact
#print axioms eliminate_no_rows

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
