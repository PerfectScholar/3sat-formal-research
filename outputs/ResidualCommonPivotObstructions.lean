import ResidualCommonPivotNative
import ResidualGuardCycle

/-! Separation from bounded binary groups and hardness of the surviving fallback. -/
namespace CanonicalResidual.CommonPivot

open Cslib.Logic.PL Cslib.Complexity

theorem guard_cycle_answer {n : Nat} (enough : 3 ≤ n) :
    tryCommon (GuardCycle.cycle n) = some true := by
  let f := GuardCycle.cycle n
  have nonempty : f ≠ [] := by
    have step : 1 < n := by omega
    have row : [(0,false),(1,false),(2,true)] ∈ f :=
      List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
        by simp [GuardCycle.guardedRows,GuardCycle.edge,step]⟩
    intro empty
    simp [empty] at row
  have available : (find f).isSome = true := by
    have shares : common f 0 = true := GuardCycle.common_zero n
    cases view : f with
    | nil => exact (nonempty view).elim
    | cons r rest => exact find_exists (v := 0) (by rw [← view]; exact shares)
  have valid : BatchBinary.shape ([],f) = true :=
    (BatchBinary.shape_iff _).mpr ⟨by simp [LocalBinary.Binary],GuardCycle.width n⟩
  have answer : ∃ b, tryCommon f = some b := by
    cases found : find f with
    | none => simp [found] at available
    | some lit =>
      exact ⟨solveAt ([],f) lit.1,by
        simp [tryCommon,BinaryPairScan.start_ternary f (GuardCycle.width n),tryPivot,valid,found]⟩
  obtain ⟨b,got⟩ := answer
  have member : f ∈ ThreeSAT :=
    ⟨fun r hr => (GuardCycle.width n r hr).le,fun _ => false,
      (GuardCycle.full_summary enough _).mpr rfl⟩
  rw [(tryCommon_sound got).mpr member] at got
  exact got

private def leftPin : Clause Nat := [(1,false),(2,false),(7,false)]
private def rightPin : Clause Nat := [(3,true),(4,false),(6,false)]

private theorem pins_mem (f : CNF Nat) {r : Clause Nat}
    (h : r ∈ DistinctSupportPins.pins.relabel Fin.val) :
    r ∈ SupportBlindReduction.reduceThreeSAT f := by
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact List.mem_append_right _ h

private theorem pins_disjoint (v : Nat) (left : touches v leftPin = true)
    (right : touches v rightPin = true) : False := by
  obtain ⟨l,hl,rfl⟩ := (touches_iff _ _).mp left
  simp only [leftPin,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> contradiction

private theorem native_pivot_missing (f : CNF Nat) :
    find (SupportBlindReduction.reduceThreeSAT f) = none := by
  let g := SupportBlindReduction.reduceThreeSAT f
  cases found : find g with
  | none => rfl
  | some l =>
    have all := List.all_eq_true.mp (find_sound found)
    have left : leftPin ∈ g := pins_mem f (by decide)
    have right : rightPin ∈ g := pins_mem f (by decide)
    exact (pins_disjoint l.1 (all _ left) (all _ right)).elim

theorem native_declined (f : CNF Nat) :
    tryCommon (SupportBlindReduction.reduceThreeSAT f) = none := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have width : ∀ r ∈ g, r.length = 3 := fun r hr =>
    ((SupportBlindReduction.reduceThreeSAT_shape f).1 r hr).1
  have missing : find g = none := native_pivot_missing f
  rw [tryCommon,BinaryPairScan.start_ternary g width,tryPivot]
  simp [missing]

def RemainingSAT : Set (CNF Nat) :=
  {f | tryCommon f = none ∧ BinaryPairScan.tryGroups f = none ∧ f ∈ ThreeSAT}

theorem remainingSAT_npHard : NPHard encCNF RemainingSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have correct := SupportBlindReduction.reduceThreeSAT_correct f
  change f ∈ ThreeSAT ↔ tryCommon g = none ∧ BinaryPairScan.tryGroups g = none ∧ g ∈ ThreeSAT
  exact ⟨fun yes => ⟨native_declined f,BinaryPairScan.native_falls_through f,
      fun r hr => (shape.1 r hr).1.le,(correct.mp yes).2⟩,
    fun yes => correct.mpr ⟨shape,yes.2.2.2⟩⟩

end CanonicalResidual.CommonPivot

#print axioms CanonicalResidual.CommonPivot.guard_cycle_answer
#print axioms CanonicalResidual.CommonPivot.remainingSAT_npHard
