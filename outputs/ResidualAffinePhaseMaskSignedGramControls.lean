import ResidualAffinePhaseMaskSignedGramSolve
import ResidualAffinePhaseMaskSignedParallelBarrier
import ResidualAffinePhaseMaskSignedParallelControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def axisX : Equations := [⟨[0],false⟩]
def axisY : Equations := [⟨[1],false⟩]
def diag : Equations := [⟨[0,1],false⟩]
def origin : Equations := axisY ++ axisX

def radial (w : Int) : Table := [([],w-1),(axisX,1),(axisY,1),(diag,1),(origin,-2)]

theorem radial_constant (w : Int) (a : Assignment) : value a (radial w) = value a [([],w)] := by
  classical
  cases x : a 0 <;> cases y : a 1 <;>
    simp [radial,axisX,axisY,diag,origin,value,indicator,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,x,y]

theorem old_radial_stable (w : Int) : Parallel.fuseOnce (radial w) = none := by
  apply Parallel.shared_point_blocks (a := fun _ => false)
  intro t used
  simp only [radial,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;>
    simp [axisX,axisY,diag,origin,AffineSystem.Holds,AffineEquation.Holds] <;> decide

private theorem ambient (ts : Table) (w : Int) (size : 2 ≤ ts.length)
    (law : ∀ a, value a ts = value a [([],w)]) :
    attempt (ts,[]) = some (replacement ([],w)) := by
  have present : below (ts,[]) = ts := by simp [below,implies]
  have noOutside : outside (ts,[]) = [] := by simp [outside,implies]
  have known := anchorWeight_exact (H := []) (ts := ts) (w := w) (by decide +kernel) law
  have constant : energy (errorTerms ([],ts)) = 0 :=
    (error_exact [] ts).mpr (by simpa only [known] using law)
  simp [attempt,present,noOutside,size,constant,known]

theorem radial_collapses (w : Int) : reduce (radial w) = replacement ([],w) := by
  have hit := ambient (radial w) w (by simp [radial]) (radial_constant w)
  change (([[],axisX,axisY,diag,origin].findSome? fun h => attempt (radial w,h)).getD (radial w)) = _
  simp [hit]

theorem nonparallel_partition_eliminated : reduce Parallel.Controls.diagonalPartition = [] := by
  have law (a : Assignment) : value a Parallel.Controls.diagonalPartition = value a [([],0)] := by
    rw [Parallel.Controls.partition_zero]
    simp
  have hit := ambient Parallel.Controls.diagonalPartition 0 (by decide +kernel) law
  let ts := Parallel.Controls.diagonalPartition
  change (([[],Parallel.Controls.e01,Parallel.Controls.e24,Parallel.Controls.e36,Parallel.Controls.e57].findSome?
    fun h => attempt (ts,h)).getD ts) = _
  change attempt (ts,[]) = some (replacement ([],0)) at hit
  simp [hit,replacement]

def signedBalance : Table := [(axisX,1),([⟨[0],true⟩],-1)]

theorem cancelling_total_leaves_nonzero_function :
    total signedBalance = 0 ∧ energy signedBalance ≠ 0 := by
  refine ⟨by decide +kernel,?_⟩
  intro zero
  have h := (energy_exact signedBalance).mp zero (fun _ => false)
  norm_num [signedBalance,axisX,value,indicator,AffineSystem.Holds,AffineEquation.Holds] at h

def unit (i : Nat) : Row := [(i,true)]
def missing : Table := [([],1),(axisX,-1),(axisY,-1),(origin,1)]
def actual : Equations := [⟨[0],true⟩,⟨[1],true⟩]

theorem missing_from_two_units : run [] [unit 0,unit 1] = missing := by decide +kernel

theorem missing_exact (a : Assignment) : value a missing = value a [(actual,1)] := by
  classical
  cases x : a 0 <;> cases y : a 1 <;>
    simp [missing,axisX,axisY,origin,actual,value,indicator,AffineSystem.Holds,AffineEquation.Holds,x,y]

private theorem different_on_anchor {ts : Table} {F : Equations} {a b : Assignment}
    (ha : F.Holds a) (hb : F.Holds b)
    (different : value a (below (ts,F)) ≠ value b (below (ts,F))) : attempt (ts,F) = none := by
  by_cases size : 2 ≤ (below (ts,F)).length
  · cases hit : attempt (ts,F) with
    | none => rfl
    | some out =>
      have live : XORSAT.solve F = true := (XORSAT.solve_eq_true_iff F).mpr ⟨a,ha⟩
      obtain ⟨w,law⟩ := (attempt_detects live size).mp ⟨out,hit⟩
      have left := law a
      have right := law b
      simp [indicator,ha,hb] at left right
      exact (different (left.trans right.symm)).elim
  · simp [attempt,size]

theorem missing_anchor_stalls : pick missing = none := by
  let z : Assignment := fun _ => false
  let o : Assignment := fun _ => true
  let x : Assignment := fun n => n == 1
  let y : Assignment := fun n => n == 0
  have noTop : attempt (missing,[]) = none := by
    refine different_on_anchor (a := z) (b := o) (by simp [AffineSystem.Holds]) (by simp [AffineSystem.Holds]) ?_
    have full : below (missing,[]) = missing := by simp [below,implies]
    rw [full]
    simp [missing_exact,indicator,actual,z,o,AffineSystem.Holds,AffineEquation.Holds]
  have noX : attempt (missing,axisX) = none := by
    refine different_on_anchor (a := z) (b := x) (by simp [axisX,z,AffineSystem.Holds,AffineEquation.Holds])
      (by simp [axisX,x,AffineSystem.Holds,AffineEquation.Holds]) ?_
    have terms : below (missing,axisX) = [(axisX,-1),(origin,1)] := by decide +kernel
    rw [terms]
    simp [axisX,axisY,origin,z,x,value,indicator,AffineSystem.Holds,AffineEquation.Holds]
  have noY : attempt (missing,axisY) = none := by
    refine different_on_anchor (a := z) (b := y) (by simp [axisY,z,AffineSystem.Holds,AffineEquation.Holds])
      (by simp [axisY,y,AffineSystem.Holds,AffineEquation.Holds]) ?_
    have terms : below (missing,axisY) = [(axisY,-1),(origin,1)] := by decide +kernel
    rw [terms]
    simp [axisX,axisY,origin,z,y,value,indicator,AffineSystem.Holds,AffineEquation.Holds]
  have noOrigin : attempt (missing,origin) = none := by
    have terms : below (missing,origin) = [(origin,1)] := by decide +kernel
    simp [attempt,terms]
  change [[],axisX,axisY,origin].findSome? (fun h => attempt (missing,h)) = none
  simp [noTop,noX,noY,noOrigin]

def partitionQuery (lastSign : Bool) : Query :=
  ([⟨[1,2,3],false⟩,⟨[0,2,4],false⟩],
    [[(1,true),(2,true)],[(0,true),(3,false)],[(1,false),(4,false)],[(0,false),(2,lastSign)]])

-- These checks replay the executable streams, separately from the kernel theorems above.
#guard Parallel.decideBounded 2400 (partitionQuery false) == none
#guard decideBounded 2400 (partitionQuery false) == some false
#guard decideBounded 2400 (partitionQuery true) == some true

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Controls
