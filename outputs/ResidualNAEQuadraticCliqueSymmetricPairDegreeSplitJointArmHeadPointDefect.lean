import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadLineCoverExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def defectHead (R : Nat) : Nat := 3*R+1

def pointDefectRamps (R t : Nat) : Ramps :=
  [(t,2),(defectHead R-t,2),(defectHead R+t-1,1),(defectHead R+t+1,1)]

theorem split_integer_ramp (t h : Int) :
    min 0 (t-1-h)+min 0 (t+1-h)=2*min 0 (t-h)-(if h=t then 1 else 0) := by
  by_cases low : h<t
  · have n : h≠t := by omega
    rw [min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega),ite_eq_right n]
    omega
  · by_cases eq : h=t
    · subst h
      simp
    · have high : t<h := by omega
      rw [min_eq_right (by omega),min_eq_right (by omega),min_eq_right (by omega),ite_eq_right eq]
      omega

theorem point_defect_tail (R t : Nat) (positive : 0<t) (inside : t≤R)
    (h : Int) (bound : h.natAbs≤R) :
    signedProfile (pointDefectRamps R t) h=2*min 0 ((t:Int)-(h.natAbs:Int)) := by
  have a : (h.natAbs:Int)≤((defectHead R-t:Nat):Int) := by
    exact_mod_cast (show h.natAbs≤defectHead R-t by unfold defectHead; omega)
  have b : (h.natAbs:Int)≤((defectHead R+t-1:Nat):Int) := by
    exact_mod_cast (show h.natAbs≤defectHead R+t-1 by unfold defectHead; omega)
  have c : (h.natAbs:Int)≤((defectHead R+t+1:Nat):Int) := by
    exact_mod_cast (show h.natAbs≤defectHead R+t+1 by unfold defectHead; omega)
  unfold signedProfile pointDefectRamps profile
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  unfold rampValue
  rw [min_eq_left (by omega : 0≤((defectHead R-t:Nat):Int)-(h.natAbs:Int)),
    min_eq_left (by omega : 0≤((defectHead R+t-1:Nat):Int)-(h.natAbs:Int)),
    min_eq_left (by omega : 0≤((defectHead R+t+1:Nat):Int)-(h.natAbs:Int))]
  ring

theorem point_defect_shift (R t : Nat) (positive : 0<t) (inside : t≤R)
    (h : Int) (bound : h.natAbs≤R) :
    signedProfile (pointDefectRamps R t) ((defectHead R:Int)+h)=
      2*((t:Int)-(defectHead R:Int)-h)+2*min 0 (-(t:Int)-h)+
        2*min 0 ((t:Int)-h)-(if h=(t:Int) then 1 else 0) := by
  have habs : |h|≤(R:Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast bound
  obtain ⟨lo,hi⟩ := abs_le.mp habs
  have pos : 0≤(defectHead R:Int)+h := by
    unfold defectHead
    push_cast
    omega
  have first : (t:Int)≤(defectHead R:Int)+h := by
    unfold defectHead at *
    push_cast
    omega
  have dsub : ((defectHead R-t:Nat):Int)=(defectHead R:Int)-(t:Int) := by
    rw [Nat.cast_sub (by unfold defectHead; omega : t≤defectHead R)]
  have esub : ((defectHead R+t-1:Nat):Int)=(defectHead R:Int)+(t:Int)-1 := by
    rw [Nat.cast_sub (by omega : 1≤defectHead R+t)]
    push_cast
    rfl
  have absShift : (((defectHead R:Int)+h).natAbs:Int)=(defectHead R:Int)+h :=
    Int.ofNat_natAbs_of_nonneg pos
  unfold signedProfile pointDefectRamps profile
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  unfold rampValue
  rw [absShift,dsub,esub]
  push_cast
  rw [min_eq_right (by omega : (t:Int)-((defectHead R:Int)+h)≤0)]
  rw [show (defectHead R:Int)-(t:Int)-((defectHead R:Int)+h)= -(t:Int)-h by ring,
    show (defectHead R:Int)+(t:Int)-1-((defectHead R:Int)+h)=(t:Int)-1-h by ring,
    show (defectHead R:Int)+(t:Int)+1-((defectHead R:Int)+h)=(t:Int)+1-h by ring]
  have split := split_integer_ramp (t:Int) h
  linarith only [split]

theorem point_defect_head_value (R t : Nat) (positive : 0<t) (inside : t≤R) :
    signedProfile (pointDefectRamps R t) (defectHead R:Int)= -2*(defectHead R:Int) := by
  have eq := point_defect_shift R t positive inside 0 (by simp)
  have nz : (0:Int)≠(t:Int) := by omega
  simp only [add_zero,sub_zero,ite_eq_right nz] at eq
  rw [min_eq_right (by omega : -(t:Int)≤0),min_eq_left (by omega : 0≤(t:Int))] at eq
  linarith only [eq]

theorem point_defect_difference (R t : Nat) (positive : 0<t) (inside : t≤R)
    (h : Int) (bound : h.natAbs≤R) :
    patchPairValue (pointDefectRamps R t) (defectHead R:Int) h=
      -4*h-(if h=(t:Int) then 1 else 0) := by
  rw [patchPairValue,point_defect_shift R t positive inside h bound,
    point_defect_tail R t positive inside h bound,point_defect_head_value R t positive inside]
  rw [Int.natCast_natAbs]
  by_cases pos : 0≤h
  · rw [abs_of_nonneg pos,min_eq_right (by omega : -(t:Int)-h≤0)]
    omega
  · rw [abs_of_nonpos (by omega : h≤0),min_eq_left (by omega : 0≤(t:Int)-h)]
    rw [show (t:Int)- -h= -(-(t:Int)-h) by ring]
    by_cases side : -(t:Int)-h≤0
    · rw [min_eq_right side,min_eq_left (by omega)]
      omega
    · rw [min_eq_left (by omega : 0≤-(t:Int)-h),min_eq_right (by omega)]
      omega

theorem point_defect_derivative (R t : Nat) (positive : 0<t) (inside : t≤R)
    (bs : Charges) (rowBound : ∀ e ∈ bs,e.2.natAbs≤R)
    (avoid : ∀ e ∈ bs, e.2≠(t:Int)) (name : Nat) (s : Nat→Int) :
    derivativeField (pointDefectRamps R t) (name,(defectHead R:Int)) bs s=
      -4*fieldRows bs s := by
  induction bs with
  | nil => simp [derivativeField,derivativeRows,fieldRows]
  | cons e bs ih =>
    have h := point_defect_difference R t positive inside e.2 (rowBound e List.mem_cons_self)
    rw [ite_eq_right (avoid e List.mem_cons_self),sub_zero] at h
    have tail := ih (fun x hx => rowBound x (List.mem_cons_of_mem _ hx))
      (fun x hx => avoid x (List.mem_cons_of_mem _ hx))
    change patchPairValue (pointDefectRamps R t) (defectHead R:Int) e.2*s e.1+
      derivativeField (pointDefectRamps R t) (name,(defectHead R:Int)) bs s=
        -4*(e.2*s e.1+fieldRows bs s)
    rw [h,tail]
    ring

theorem point_defect_head_fit_iff (R t : Nat) (positive : 0<t) (inside : t≤R)
    (bs : Charges) (radius : baseRadius bs≤R) (avoid : ∀ e ∈ bs, e.2≠(t:Int)) (name : Nat) :
    HeadFits (pointDefectRamps R t) (name,(defectHead R:Int)) bs ↔
      ¬∃ s : Nat→Int, Ternary s ∧ fieldRows bs s=(t:Int) := by
  have rows : ∀ e ∈ bs,e.2.natAbs≤R := fun e he => (row_weight_bound bs he).trans radius
  have condition (s : Nat→Int) (valid : Ternary s) :
      patchPairValue (pointDefectRamps R t) (defectHead R:Int) (fieldRows bs s)=
      -4*fieldRows bs s-(if fieldRows bs s=(t:Int) then 1 else 0) :=
    point_defect_difference R t positive inside _ ((field_radius _ s valid).trans radius)
  have derivative (s : Nat→Int) := point_defect_derivative R t positive inside bs rows avoid name s
  constructor
  · intro fit bad
    obtain ⟨s,valid,hit⟩ := bad
    have eq := fit s valid
    change signedProfile (pointDefectRamps R t) ((defectHead R:Int)+fieldRows bs s)=
      signedProfile (pointDefectRamps R t) (fieldRows bs s)+
      signedProfile (pointDefectRamps R t) (defectHead R:Int)+_ at eq
    have diff := condition s valid
    rw [derivative] at eq
    rw [ite_eq_left hit,patchPairValue] at diff
    omega
  · intro missing s valid
    have away : fieldRows bs s≠(t:Int) := fun hit => missing ⟨s,valid,hit⟩
    have diff := condition s valid
    rw [ite_eq_right away,sub_zero,patchPairValue] at diff
    change signedProfile (pointDefectRamps R t) ((defectHead R:Int)+fieldRows bs s)=
      signedProfile (pointDefectRamps R t) (fieldRows bs s)+
      signedProfile (pointDefectRamps R t) (defectHead R:Int)+_
    rw [derivative]
    omega

#print axioms point_defect_difference
#print axioms point_defect_head_fit_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

