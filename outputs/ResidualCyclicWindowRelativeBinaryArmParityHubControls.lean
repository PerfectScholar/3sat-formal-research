import ResidualCyclicWindowRelativeBinaryArmParityHub
import ResidualCyclicWindowRelativeBinaryArmGuardRepairBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

def wide (k : Nat) : Rows := [⟨targetNames k,false⟩,pin 0 false]

private theorem wide_shape {k : Nat} (hi : 0 < k) :
    normalized k (wide k) = [⟨targetNames k,false⟩] := by
  let ns := targetNames k
  have nd : ns.Nodup := List.nodup_range.map (fun a b eq => by omega)
  have self : (ns.filter ns.contains) = ns :=
    List.filter_eq_self.mpr fun v h => List.contains_iff_mem.mpr h
  have nozero : 0 ∉ ns := fun h => by have w := (targetNames_exact k 0).mp h; omega
  have nz : ns.isEmpty = false := by
    have size : ns.length = k := by simp [ns,targetNames]
    cases eq : ns
    · rw [eq] at size
      simp at size
      omega
    · rfl
  have boardFirst : AffineRows.canonical ns ⟨ns,false⟩ = ⟨ns,false⟩ := by
    unfold AffineRows.canonical
    have coefficients : XORSAT.coefficient ns = ns.contains := funext (AffineRows.coefficient_mem ns nd)
    rw [coefficients,self]
  have boardSecond : AffineRows.canonical ns ⟨[],false⟩ = ⟨[],false⟩ := by
    unfold AffineRows.canonical
    simp [XORSAT.coefficient,Bool.zero_eq_false]
  change AffineRows.normalize ns (kernel ns [⟨ns,false⟩,pin 0 false]) = _
  have nothing : ([0] : List Nat).filter ns.contains = [] := by simp [nozero]
  simp only [kernel,List.map_cons,List.map_nil,self,pin,nothing,AffineRows.normalize,boardFirst,boardSecond]
  simp [AffineRows.trim,AffineRows.nontrivial,nz,ns]

theorem wide_admitted {k : Nat} (hi : 0 < k) : admitted k (wide k) = true := by
  have hub : k ∈ targetNames k := (targetNames_exact k k).mpr (by omega)
  have separate : separated k (normalized k (wide k)) = true := by rw [wide_shape hi]; simp [separated]
  apply admitted_exact.mpr
  refine ⟨⟨k,hub,separate⟩,fun a ha => (repair_choice hub separate ha).mpr ?_⟩
  rw [wide_shape hi]
  let e : AffineEquation Nat := ⟨targetNames k,false⟩
  let b := ((tailAt k e).map fun v => !a v).sum
  refine ⟨b,?_,?_⟩
  · have off := (pin_exact a 0 false).mp (ha _ (by simp [wide]))
    intro activeHub
    simp [active,off] at activeHub
  · intro row seen _
    obtain rfl := List.mem_singleton.mp seen
    simp [rhsAt,b,e,hub]

theorem wide_satisfiable (k : Nat) : Satisfiable (wide k,board k) := by
  refine ⟨fun _ => false,?_,(board_exact k _).mpr (by simp)⟩
  intro e he
  simp only [wide,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have zero (l : List Nat) : ((l.map fun _ => (false : Bool)).sum) = false := by
      induction l with
      | nil => rfl
      | cons _ rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl
    exact zero _
  · exact (pin_exact _ _ _).mpr rfl

theorem wide_decided {k : Nat} (hi : 0 < k) : attempt (wide k,board k) = some true := by
  have length : (board k).length = k := by simp [board]
  have solved := (XORSAT.solve_eq_true_iff (wide k)).mpr
    (by obtain ⟨a,ha,_⟩ := wide_satisfiable k; exact ⟨a,ha⟩)
  simp [attempt,length,wide_admitted hi,solved]

def switchRows (opposed : Bool) : Rows :=
  [pin 0 false, pin 1 true, ⟨[1,2],false⟩, ⟨[3,4],false⟩, ⟨[1,3],opposed⟩,
    ⟨[5,6,7],false⟩,⟨[5,8,9],true⟩]

def switchState (opposed : Bool) : State := (switchRows opposed,board 5)

theorem switch_sat : Satisfiable (switchState true) := by
  let a (v : Nat) : Bool := v == 1 || v == 2 || v == 6 || v == 7 || v == 8
  refine ⟨a,?_,?_⟩
  · simp [switchState,switchRows,pin,AffineSystem.Holds,AffineEquation.Holds,a]
    decide +kernel
  · decide +kernel

theorem switch_unsat : ¬ Satisfiable (switchState false) := by
  rintro ⟨a,rows,ordinary⟩
  have g1 := (pin_exact a 1 true).mp (rows _ (by simp [switchState,switchRows]))
  have g2 := ((tie_exact a 1 2).mp (rows ⟨[1,2],false⟩ (by simp [switchState,switchRows]))).symm.trans g1
  have g3 := ((tie_exact a 1 3).mp (rows ⟨[1,3],false⟩ (by simp [switchState,switchRows]))).symm.trans g1
  have g4 := ((tie_exact a 3 4).mp (rows ⟨[3,4],false⟩ (by simp [switchState,switchRows]))).symm.trans g3
  have h6 := (board_exact 5 a).mp ordinary 1 (by decide) g1
  have h7 := (board_exact 5 a).mp ordinary 2 (by decide) g2
  have h8 := (board_exact 5 a).mp ordinary 3 (by decide) g3
  have h9 := (board_exact 5 a).mp ordinary 4 (by decide) g4
  have h0 := rows ⟨[5,6,7],false⟩ (by simp [switchState,switchRows])
  have h1 := rows ⟨[5,8,9],true⟩ (by simp [switchState,switchRows])
  change ([a 5,a 6,a 7] : List Bool).sum = false at h0
  change ([a 5,a 8,a 9] : List Bool).sum = true at h1
  change a 6 = true at h6
  change a 7 = true at h7
  change a 8 = true at h8
  change a 9 = true at h9
  rw [h6,h7] at h0
  rw [h8,h9] at h1
  rw [h1] at h0
  exact Bool.false_ne_true h0.symm

def overlap : Rows :=
  [pin 0 true, pin 1 false, pin 2 true, pin 3 true, ⟨[4,5,6],false⟩,⟨[4,5,7],true⟩]

theorem overlap_unsat : ¬ Satisfiable (overlap,board 4) := by
  rintro ⟨a,rows,ordinary⟩
  have b0 := (pin_exact a 0 true).mp (rows _ (by simp [overlap]))
  have b2 := (pin_exact a 2 true).mp (rows _ (by simp [overlap]))
  have b3 := (pin_exact a 3 true).mp (rows _ (by simp [overlap]))
  have v4 := (board_exact 4 a).mp ordinary 0 (by decide) b0
  have v6 := (board_exact 4 a).mp ordinary 2 (by decide) b2
  have v7 := (board_exact 4 a).mp ordinary 3 (by decide) b3
  have h0 := rows ⟨[4,5,6],false⟩ (by simp [overlap])
  have h1 := rows ⟨[4,5,7],true⟩ (by simp [overlap])
  change ([a 4,a 5,a 6] : List Bool).sum = false at h0
  change ([a 4,a 5,a 7] : List Bool).sum = true at h1
  change a 6 = true at v6
  change a 7 = true at v7
  rw [v6] at h0
  rw [v7] at h1
  rw [h1] at h0
  exact Bool.false_ne_true h0.symm

/-- The previous unbounded local-probe obstruction is refused by the full parity test. -/
theorem opposite_not_admitted {k : Nat} (hi : 0 < k) :
    admitted k (Barrier.oppositeParity k) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have target : k ∈ targetNames k := (targetNames_exact k k).mpr (by omega)
  obtain ⟨a,model,_⟩ := Barrier.proper_demand_extends (wanted := [])
    (⟨k,target,by simp⟩ : ∃ v ∈ targetNames k,v ∉ ([] : List Nat))
  obtain ⟨b,_,rows,body⟩ := (admitted_exact.mp yes).2 a model
  exact Barrier.full_demand_impossible k ⟨b,rows,body⟩

#eval ([true,false] : List Bool).map fun opposed =>
  let s := switchState opposed
  (opposed,separated 5 (normalized 5 s.1),GuardRepair.admitted 5 s.1,admitted 5 s.1,attempt s)
#eval let K := normalized 4 overlap
  (separated 4 K,noCross overlap (failures 4 4 false K) (failures 4 4 true K),attempt (overlap,board 4))
#eval ([3,16] : List Nat).map fun k => (k,attempt (wide k,board k))

#print axioms wide_admitted
#print axioms wide_decided
#print axioms switch_sat
#print axioms switch_unsat
#print axioms overlap_unsat
#print axioms opposite_not_admitted

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub.Controls
