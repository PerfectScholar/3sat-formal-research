import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev ScaledCenter := Int × Nat
abbrev ScaledCenters := List ScaledCenter
abbrev ScaledRequest := ScaledCenters × Nat

def centerValue (c : ScaledCenter) (k : Nat) : Int := min 0 (c.1-(c.2:Int)*(k:Int))

def centerOffset (c : ScaledCenter) : Int := min 0 c.1

def centerRamps (c : ScaledCenter) : Ramps :=
  if c.1 ≤ 0 then [(0,c.2)]
  else if c.2 = 0 then []
  else
    let t := c.1.natAbs/c.2
    let r := c.1.natAbs%c.2
    [(t,c.2-r),(t+1,r)]

theorem center_ramps_exact (c : ScaledCenter) (k : Nat) :
    centerValue c k = centerOffset c+profile (centerRamps c) k := by
  rcases c with ⟨a,g⟩
  by_cases nonpos : a ≤ 0
  · have low : a-(g:Int)*(k:Int) ≤ 0 := by
      have h : 0 ≤ (g:Int)*(k:Int) := mul_nonneg (by omega) (by omega)
      omega
    simp [centerValue,centerOffset,centerRamps,nonpos,profile,rampValue,min_eq_right low]
    ring
  · by_cases zero : g=0
    · subst g
      simp [centerValue,centerOffset,centerRamps,nonpos,profile]
    · let t := a.natAbs/g
      let r := a.natAbs%g
      have gp : 0 < g := by omega
      have ap : 0 ≤ a := by omega
      have rlt : r < g := Nat.mod_lt _ gp
      have e : a=(g:Int)*(t:Int)+(r:Int) := by
        have d := Nat.mod_add_div a.natAbs g
        have d' : (a.natAbs:Int) = (g:Int)*(t:Int)+(r:Int) := by
          exact_mod_cast (show a.natAbs=g*t+r by simpa [t,r,add_comm] using d.symm)
        rwa [Int.natCast_natAbs,abs_of_nonneg ap] at d'
      have castSub : ((g-r:Nat):Int)=(g:Int)-(r:Int) := Nat.cast_sub (by omega)
      have offset : centerOffset (a,g)=0 := min_eq_left ap
      unfold centerValue
      rw [offset]
      simp only [centerRamps,nonpos,zero,ite_false,profile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,zero_add]
      change min 0 (a-(g:Int)*(k:Int)) =
        ((g-r:Nat):Int)*rampValue t k+(r:Int)*rampValue (t+1) k
      rw [castSub]
      by_cases before : k ≤ t
      · have le : (g:Int)*(k:Int) ≤ (g:Int)*(t:Int) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have high : 0 ≤ a-(g:Int)*(k:Int) := by omega
        unfold rampValue
        rw [min_eq_left high,min_eq_left (by omega : 0 ≤ (t:Int)-(k:Int)),
          min_eq_left (by omega : 0 ≤ ((t+1:Nat):Int)-(k:Int))]
        ring
      · have le : (g:Int)*((t+1:Nat):Int) ≤ (g:Int)*(k:Int) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        push_cast at le
        have low : a-(g:Int)*(k:Int) ≤ 0 := by
          linarith only [e,le,show (r:Int) ≤ (g:Int) by omega]
        rw [min_eq_right low]
        unfold rampValue
        rw [min_eq_right (by omega : (t:Int)-(k:Int) ≤ 0),
          min_eq_right (by omega : ((t+1:Nat):Int)-(k:Int) ≤ 0)]
        push_cast
        linarith only [e]

def centerListValue (cs : ScaledCenters) (k : Nat) : Int := (cs.map fun c => centerValue c k).sum

def listOffset (cs : ScaledCenters) : Int := (cs.map centerOffset).sum

def normalizedRamps (cs : ScaledCenters) : Ramps := cs.flatMap centerRamps

theorem profile_append (rs ts : Ramps) (k : Nat) : profile (rs++ts) k = profile rs k+profile ts k := by
  simp [profile,List.map_append,List.sum_append]

theorem normalized_ramps_exact (cs : ScaledCenters) (k : Nat) :
    centerListValue cs k = listOffset cs+profile (normalizedRamps cs) k := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h := center_ramps_exact c k
    simp only [centerListValue,listOffset,normalizedRamps,List.flatMap_cons,List.map_cons,List.sum_cons,
      profile_append] at ih ⊢
    linarith only [h,ih]

theorem normalized_ramps_length (cs : ScaledCenters) : (normalizedRamps cs).length ≤ 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : (centerRamps c).length ≤ 2 := by unfold centerRamps; split <;> simp; split <;> simp
    simp only [normalizedRamps,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

def scaledCheck (p : ScaledRequest) : Bool := squareCheck (normalizedRamps p.1,p.2)

theorem scaled_check_exact (p : ScaledRequest) :
    scaledCheck p = true ↔
      ∀ k ≤ p.2, centerListValue p.1 k =
        listOffset p.1-(slope (normalizedRamps p.1):Int)*(k:Int)^2 := by
  rw [scaledCheck,square_check_exact]
  unfold SquareProfile
  change (∀ k ≤ p.2, profile (normalizedRamps p.1) k =
    -(slope (normalizedRamps p.1):Int)*(k:Int)^2) ↔ _
  constructor
  · intro h k hk
    rw [normalized_ramps_exact,h k hk]
    ring
  · intro h k hk
    have e := h k hk
    rw [normalized_ramps_exact] at e
    linarith only [e]

#print axioms center_ramps_exact
#print axioms normalized_ramps_exact
#print axioms normalized_ramps_length
#print axioms scaled_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

