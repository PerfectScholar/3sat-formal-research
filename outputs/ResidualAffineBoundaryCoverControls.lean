import ResidualAffineBoundaryCoverHardness
import ResidualAffineBoundaryCoverBatch
import ResidualJointPhaseHull

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def point (x y z : Bool) : CNF Nat := [[(0,x)],[(1,y)],[(2,z)]]

def even : Four := ((point false false false,point false true true),
  (point true false true,point true true false))

def flipped : Four := ((point false false false,point false true true),
  (point true false true,point true true true))

def odd : Four := ((point false false true,point false true false),
  (point true false false,point true true true))

def border : List Nat := [0,1,2]

def parity : Equations := [⟨[0,1,2],false⟩]

theorem point_eval (x y z : Bool) (a : Assignment) : (point x y z).eval a = true ↔
    a 0 = x ∧ a 1 = y ∧ a 2 = z := by
  simp [point,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil]

theorem even_parity : Represents border (phases even) parity := by
  constructor
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ h => h
  · intro a
    cases hx : a 0 <;> cases hy : a 1 <;> cases hz : a 2 <;>
      simp [parity,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,
        Members,phases,even,point_eval,hx,hy,hz]

theorem odd_parity : Represents border (phases odd) [⟨[0,1,2],true⟩] := by
  constructor
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ h => h
  · intro a
    cases hx : a 0 <;> cases hy : a 1 <;> cases hz : a 2 <;>
      simp [AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,
        Members,phases,odd,point_eval,hx,hy,hz]

private theorem point_shape (x y z : Bool) : (point x y z).vars ⊆ border ∧
    ∀ c ∈ point x y z, c.length ≤ 2 := by
  have names : (point x y z).vars = border := by rfl
  refine ⟨fun _ h => names ▸ h,?_⟩
  intro c mem
  simp only [point,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp

private theorem even_shape : ScopedBinary border (phases even) := by
  intro f mem
  simp only [phases,even,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact point_shape _ _ _

private theorem flipped_shape : ScopedBinary border (phases flipped) := by
  intro f mem
  simp only [phases,flipped,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact point_shape _ _ _

private theorem odd_shape : ScopedBinary border (phases odd) := by
  intro f mem
  simp only [phases,odd,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact point_shape _ _ _

theorem even_affine_found : (check (even,border)).isSome = true :=
  (check_complete even_shape).mpr ⟨parity,even_parity⟩

theorem even_binary_declines : JointPhaseHull.checked (phases even) = none := by
  decide +kernel

theorem flipped_affine_declines : (check (flipped,border)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨H,_,hex⟩ := (check_complete flipped_shape).mp found
  let x : Assignment := fun _ => false
  let y : Assignment := fun v => v == 1 || v == 2
  let z : Assignment := fun v => v == 0 || v == 2
  have one : Members (phases flipped) x := ⟨point false false false,by simp [phases,flipped],rfl⟩
  have two : Members (phases flipped) y := ⟨point false true true,by simp [phases,flipped],rfl⟩
  have three : Members (phases flipped) z := ⟨point true false true,by simp [phases,flipped],rfl⟩
  let w : Assignment := fun v => (x v + y v) + z v
  have on : H.Holds w := Hardness.triple_holds ((hex x).mpr one) ((hex y).mpr two) ((hex z).mpr three)
  have hit := (hex w).mp on
  have wx : w 0 = true := rfl
  have wy : w 1 = true := rfl
  have wz : w 2 = false := rfl
  simp [Members,phases,flipped,point_eval,wx,wy,wz] at hit

theorem same_supports : (phases even).map (List.map (List.map Prod.fst)) =
    (phases flipped).map (List.map (List.map Prod.fst)) := rfl

private theorem batch_decides {p : Batch.Input} {b : Bool}
    (admitted : (Batch.compile p).isSome = true) (answer : b = true ↔ ∃ a, Batch.Models p a) :
    Batch.solve p = some b := by
  cases h : Batch.compile p with
  | none => simp [h] at admitted
  | some H =>
    have decision : Batch.solve p = some (XORSAT.solve H) := by simp [Batch.solve,h]
    have same := Bool.eq_iff_iff.mpr ((Batch.solve_exact decision).trans answer.symm)
    exact same ▸ decision

theorem equal_parity_batch : Batch.solve ([even,even],border) = some true := by
  apply batch_decides
  · apply (Batch.compile_complete _).mpr
    intro f mem
    have same : f = even := by simpa using mem
    subst f
    exact ⟨even_shape,parity,even_parity⟩
  · refine ⟨fun _ => ⟨fun _ => false,?_⟩,fun _ => rfl⟩
    intro f mem
    have same : f = even := by simpa using mem
    subst f
    exact ⟨point false false false,by simp [phases,even],rfl⟩

theorem opposite_parity_batch : Batch.solve ([even,odd],border) = some false := by
  apply batch_decides
  · apply (Batch.compile_complete _).mpr
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨even_shape,parity,even_parity⟩
    · exact ⟨odd_shape,[⟨[0,1,2],true⟩],odd_parity⟩
  · refine ⟨fun no => Bool.noConfusion no,?_⟩
    rintro ⟨a,on⟩
    have he := (even_parity.2 a).mpr (on even (by simp)) _ List.mem_cons_self
    have ho := (odd_parity.2 a).mpr (on odd (by simp)) _ List.mem_cons_self
    change (([0,1,2].map a).sum : Bool) = false at he
    change (([0,1,2].map a).sum : Bool) = true at ho
    exact he.symm.trans ho

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Controls
