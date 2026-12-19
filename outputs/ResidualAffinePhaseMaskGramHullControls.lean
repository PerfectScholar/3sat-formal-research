import ResidualAffinePhaseMaskGramHullRun
import ResidualAffinePhaseMaskSignedGramControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Controls

open Cslib.Logic.PL
open AffineRows (Equations)
open Cofactor (Assignment)
open Gram.Controls (missing actual origin missing_exact)

theorem recognize_shape {ts out : Table} (h : recognize ts = some out) :
    out = [] ∨ ∃ F w, out = [(F,w)] := by
  cases found : hull ts with
  | none => exact Or.inl (by simpa [recognize,found] using h.symm)
  | some F =>
    by_cases same : energy (errorTerms (F,ts)) = 0
    · have out' : out = replacement (F,anchorWeight (F,ts)) := by simpa [recognize,found,same] using h.symm
      rw [out']
      unfold replacement
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,_,rfl⟩
    · simp [recognize,found,same] at h

theorem recognize_iff (ts : Table) :
    (∃ out, recognize ts = some out) ↔ ∃ F w, ∀ a, value a ts = value a [(F,w)] := by
  constructor
  · rintro ⟨out,hit⟩
    rcases recognize_shape hit with empty | ⟨F,w,eq⟩
    · refine ⟨[],0,fun a => ?_⟩
      have h := recognize_value hit a
      rw [empty] at h
      simpa [value] using h.symm
    · exact ⟨F,w,fun a => by simpa only [eq] using (recognize_value hit a).symm⟩
  · rintro ⟨F,w,same⟩
    exact recognize_complete same

theorem missing_anchor_recovers :
    Gram.pick missing = none ∧ ∃ out : Table, recognize missing = some out ∧ out.length = 1 := by
  refine ⟨Gram.Controls.missing_anchor_stalls,?_⟩
  obtain ⟨out,hit⟩ := recognize_complete missing_exact
  refine ⟨out,hit,?_⟩
  rcases recognize_shape hit with empty | ⟨F,w,eq⟩
  · have h := recognize_value hit (fun _ => true)
    rw [empty,missing_exact] at h
    norm_num [value,indicator,actual,AffineSystem.Holds,AffineEquation.Holds] at h
  · simp [eq]

def threePoints : Table := [([],1),(origin,-1)]

theorem three_points_value (a : Assignment) : value a threePoints = if a 0 || a 1 then 1 else 0 := by
  classical
  cases x : a 0 <;> cases y : a 1 <;>
    simp [threePoints,origin,Gram.Controls.axisX,Gram.Controls.axisY,value,indicator,AffineSystem.Holds,AffineEquation.Holds,x,y]

theorem nonaffine_support_refuses : recognize threePoints = none := by
  cases hit : recognize threePoints with
  | none => rfl
  | some out =>
    obtain ⟨F,w,law⟩ := (recognize_iff threePoints).mp ⟨out,hit⟩
    let x : Assignment := fun i => i == 0
    let y : Assignment := fun i => i == 1
    let xy : Assignment := fun i => x i + y i
    have one_of (a : Assignment) (yes : value a threePoints = 1) : F.Holds a ∧ w = 1 := by
      rw [law a,value_single] at yes
      by_cases h : F.Holds a <;> simp [indicator,h] at yes ⊢
      exact yes
    have onX := one_of x (by simp [three_points_value,x])
    have onY := one_of y (by simp [three_points_value,y])
    have onXY := one_of xy (by simp [three_points_value,xy,x,y,Bool.add_eq_xor])
    have inF := twist_holds onX.1 onY.1 onXY.1
    have zero : twist x y xy = fun _ => false := by
      funext v
      change (x v+y v)+(x v+y v) = false
      cases x v <;> cases y v <;> decide
    rw [zero] at inF
    have bad := law (fun _ => false)
    simp [three_points_value,indicator,inF,onX.2] at bad

def evenParity : Equations := [⟨[0,1,2],false⟩]
def oddParity : Equations := [⟨[0,1,2],true⟩]
def tilted : Table := [([],1),(evenParity,-1)]

theorem tilted_exact (a : Assignment) : value a tilted = value a [(oddParity,1)] := by
  classical
  have opposite : oddParity.Holds a ↔ ¬ evenParity.Holds a := by
    simpa only [oddParity,evenParity,AffineSystem.Holds,List.forall_mem_singleton,AffineWidthTwo.negate,Bool.not_false] using
      (AffineWidthTwo.negate_exact ⟨[0,1,2],false⟩ a)
  have ambient : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  by_cases h : evenParity.Holds a
  · have noOdd : ¬ oddParity.Holds a := fun on => (opposite.mp on) h
    simp [tilted,value,indicator,h,noOdd,ambient]
  · have odd := opposite.mpr h
    simp [tilted,value,indicator,h,odd,ambient]

theorem tilted_reconstructs : ∃ out, recognize tilted = some out := recognize_complete tilted_exact

def units : Query := ([],[Gram.Controls.unit 0,Gram.Controls.unit 1])

-- Executable comparisons, in addition to the kernel proofs.
#guard (hull tilted).map List.length == some 1
#guard (Gram.bounded 128 units).isNone
#guard (bounded 128 units).map List.length == some 1
#guard decideBounded 128 units == some true

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Controls
