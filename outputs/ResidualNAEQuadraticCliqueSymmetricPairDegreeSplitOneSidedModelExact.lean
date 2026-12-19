import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitOneSidedModelField

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective

set_option maxHeartbeats 2700000

def outsideRadius (m : Model) (u v : Nat) : Int := radius (outsideNames m u v).toFinset (coeff m u)

def wholeRadius (m : Model) (u : Nat) : Int := radius (incidentNames m u).toFinset (coeff m u)

def ValidSign (sign : Int) : Prop := sign = -1 ∨ sign = 1

def SpinValue (x : Int) : Prop := x = -1 ∨ x = 0 ∨ x = 1

def signedMove (u v : Nat) (sign : Int) (s : Nat → Int) : Nat → Int :=
  updateSpin s u (sign*s v)

def SignedSafe (m : Model) (u v : Nat) (sign : Int) : Prop :=
  ∀ s : Nat → Int, Ternary s → energy m (signedMove u v sign s) ≤ energy m s

def ZeroSafe (m : Model) (u : Nat) : Prop :=
  ∀ s : Nat → Int, Ternary s → energy m (updateSpin s u 0) ≤ energy m s

theorem update_ternary {s : Nat → Int} {u : Nat} {x : Int} (valid : Ternary s) (value : SpinValue x) :
    Ternary (updateSpin s u x) := by
  intro w
  by_cases h : w = u
  · simpa [updateSpin,h,SpinValue] using value
  · simpa [updateSpin,h] using valid w

theorem sign_value {sign x : Int} (sgn : ValidSign sign) (h : SpinValue x) : SpinValue (sign*x) := by
  rcases sgn with rfl | rfl <;> rcases h with rfl | rfl | rfl <;> norm_num [SpinValue]

theorem sign_involutive {sign : Int} (sgn : ValidSign sign) (x : Int) : sign*(sign*x) = x := by
  rcases sgn with rfl | rfl <;> ring

theorem signed_move_delta (m : Model) (u v : Nat) (sign : Int) (sgn : ValidSign sign) (s : Nat → Int) :
    energy m (signedMove u v sign s)-energy m s =
      localEnergy (localDiag m u) (sign*coeff m u v) (outsideNames m u v).toFinset (coeff m u)
        (sign*s v) (sign*s v) s -
      localEnergy (localDiag m u) (sign*coeff m u v) (outsideNames m u v).toFinset (coeff m u)
        (s u) (sign*s v) s := by
  unfold signedMove
  rw [extracted_local_delta,local_energy_delta]
  unfold outsideField
  rcases sgn with rfl | rfl <;> ring

private theorem outside_agrees (m : Model) (u v : Nat) {s t : Nat → Int}
    (same : ∀ w ∈ outsideNames m u v, t w = s w) :
    spinField (outsideNames m u v).toFinset (coeff m u) t =
      spinField (outsideNames m u v).toFinset (coeff m u) s := by
  unfold spinField
  apply Finset.sum_congr rfl
  intro w hw
  rw [same w (List.mem_toFinset.mp hw)]

theorem signed_safe_local {m : Model} {u v : Nat} {sign : Int} (distinct : u ≠ v) (sgn : ValidSign sign) :
    SignedSafe m u v sign ↔
      LocalSafe (localDiag m u) (sign*coeff m u v) (outsideNames m u v).toFinset (coeff m u) := by
  constructor
  · intro safe s valid a b ha hb
    let t := updateSpin (updateSpin s u a) v (sign*b)
    have tv : t v = sign*b := by simp [t,updateSpin]
    have tu : t u = a := by simp [t,updateSpin,distinct]
    have tt : Ternary t := update_ternary (update_ternary valid ha) (sign_value sgn hb)
    have agrees : ∀ w ∈ outsideNames m u v, t w = s w := by
      intro w hw
      have off := outside_away hw
      simp [t,updateSpin,off.1,off.2]
    have field := outside_agrees m u v agrees
    have delta := signed_move_delta m u v sign sgn t
    rw [tu,tv,sign_involutive sgn b] at delta
    have canonical (x : Int) :
        localEnergy (localDiag m u) (sign*coeff m u v) (outsideNames m u v).toFinset (coeff m u) x b t =
          localEnergy (localDiag m u) (sign*coeff m u v) (outsideNames m u v).toFinset (coeff m u) x b s := by
      simp only [localEnergy,field]
    rw [canonical b,canonical a] at delta
    have paid := safe t tt
    omega
  · intro safe s valid
    have check := safe s valid (s u) (sign*s v) (valid u) (sign_value sgn (valid v))
    have delta := signed_move_delta m u v sign sgn s
    omega

theorem signed_safe_iff {m : Model} {u v : Nat} {sign : Int} (distinct : u ≠ v) (sgn : ValidSign sign) :
    SignedSafe m u v sign ↔ outsideRadius m u v ≤ localDiag m u ∧
      sign*coeff m u v+localDiag m u+outsideRadius m u v ≤ 0 :=
  (signed_safe_local distinct sgn).trans (local_safe_iff ..)

theorem zero_safe_iff (m : Model) (u : Nat) : ZeroSafe m u ↔ wholeRadius m u ≤ localDiag m u := by
  constructor
  · intro safe
    let base := maximizing (coeff m u)
    let t := updateSpin base u (-1)
    have valid : Ternary t := update_ternary (maximizing_ternary _) (by simp [SpinValue])
    have tu : t u = -1 := by simp [t,updateSpin]
    have field : spinField (incidentNames m u).toFinset (coeff m u) t = wholeRadius m u := by
      unfold wholeRadius
      rw [← field_attains_radius (incidentNames m u).toFinset (coeff m u)]
      unfold spinField
      apply Finset.sum_congr rfl
      intro w hw
      have mem := List.mem_toFinset.mp hw
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp mem)
      simp [t,updateSpin,incident_away hd,base]
    have delta := energy_update_delta m u t 0
    rw [incident_field_all,field,tu] at delta
    norm_num at delta
    have paid := safe t valid
    omega
  · intro safe s valid
    have delta := energy_update_delta m u s 0
    rw [incident_field_all] at delta
    have ⟨lower,upper⟩ := field_bounds (incidentNames m u).toFinset (coeff m u) valid
    change -wholeRadius m u ≤ _ at lower
    change _ ≤ wholeRadius m u at upper
    rcases valid u with h | h | h <;> rw [h] at delta <;> norm_num at delta <;> omega

def targetName (u v w : Nat) : Nat := if w = u then v else w

def factor (u : Nat) (sign : Int) (w : Nat) : Int := if w = u then sign else 1

def movedCharge (u v : Nat) (sign : Int) (d : Nat × Int) : Nat × Int :=
  (targetName u v d.1,d.2*(factor u sign d.1)^2)

def movedCoupling (u v : Nat) (sign : Int) (w : Coupling) : Coupling :=
  ((targetName u v w.1.1,targetName u v w.1.2),w.2*factor u sign w.1.1*factor u sign w.1.2)

def contractModel (m : Model) (u v : Nat) (sign : Int) : Model :=
  ((m.1.map (movedCharge u v sign)).filter fun d => d.2 != 0,
    (m.2.map (movedCoupling u v sign)).filter fun w => w.2 != 0)

private theorem move_factor (u v w : Nat) (sign : Int) (s : Nat → Int) :
    signedMove u v sign s w = factor u sign w*s (targetName u v w) := by
  by_cases h : w = u <;> simp [signedMove,updateSpin,factor,targetName,h]

private theorem unary_filter (ds : Charges) (s : Nat → Int) :
    ((ds.filter fun d => d.2 != 0).map (unary s)).sum = (ds.map (unary s)).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d.2 = 0
    · simp [unary,h] at ih ⊢
      exact ih
    · simp only [List.filter_cons,bne_iff_ne.mpr h,ite_true,List.map_cons,List.sum_cons,ih]

private theorem bond_filter (ws : List Coupling) (s : Nat → Int) :
    ((ws.filter fun w => w.2 != 0).map (bond s)).sum = (ws.map (bond s)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w.2 = 0
    · simp [bond,h] at ih ⊢
      exact ih
    · simp only [List.filter_cons,bne_iff_ne.mpr h,ite_true,List.map_cons,List.sum_cons,ih]

theorem contract_energy (m : Model) (u v : Nat) (sign : Int) (s : Nat → Int) :
    energy (contractModel m u v sign) s = energy m (signedMove u v sign s) := by
  simp only [energy,contractModel,unary_filter,bond_filter,List.map_map]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_def,movedCharge,unary,move_factor]
    ring
  · congr 1
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_def,movedCoupling,bond,move_factor]
    ring

theorem signed_move_ternary {u v : Nat} {sign : Int} {s : Nat → Int}
    (sgn : SpinValue sign) (valid : Ternary s) : Ternary (signedMove u v sign s) := by
  apply update_ternary valid
  rcases sgn with rfl | rfl | rfl <;> rcases valid v with h | h | h <;> rw [h] <;> norm_num [SpinValue]

theorem contract_feasible {m : Model} {u v : Nat} {sign : Int} (sgn : SpinValue sign)
    (safe : SignedSafe m u v sign) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (contractModel m u v sign) s < threshold := by
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,?_⟩
    rw [contract_energy]
    exact (safe s hs).trans_lt h
  · rintro ⟨s,hs,h⟩
    refine ⟨signedMove u v sign s,signed_move_ternary sgn hs,?_⟩
    rwa [contract_energy] at h

theorem zero_contract_feasible {m : Model} {u v : Nat} (safe : ZeroSafe m u) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (contractModel m u v 0) s < threshold := by
  apply contract_feasible (sgn := by simp [SpinValue]) _ threshold
  intro s hs
  simpa only [signedMove,zero_mul] using safe s hs

#print axioms signed_safe_iff
#print axioms zero_safe_iff
#print axioms contract_energy
#print axioms contract_feasible
#print axioms zero_contract_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective
