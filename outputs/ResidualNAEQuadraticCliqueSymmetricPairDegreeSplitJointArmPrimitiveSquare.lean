import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmModelNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def listGcd (xs : List Nat) : Nat := xs.foldr Nat.gcd 0

theorem list_gcd_dvd (xs : List Nat) (x : Nat) (hx : x ∈ xs) : listGcd xs ∣ x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    change a.gcd (listGcd xs) ∣ x
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.gcd_dvd_left ..
    · exact (Nat.gcd_dvd_right ..).trans (ih h)

theorem dvd_list_gcd (xs : List Nat) (d : Nat) (h : ∀ x ∈ xs, d ∣ x) : d ∣ listGcd xs := by
  induction xs with
  | nil => simp [listGcd]
  | cons x xs ih =>
    exact Nat.dvd_gcd (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem list_gcd_scale (xs : List Nat) (g : Nat) :
    listGcd (xs.map fun x => g*x)=g*listGcd xs := by
  induction xs with
  | nil => simp [listGcd]
  | cons x xs ih =>
    change (g*x).gcd (listGcd (xs.map fun x => g*x))=g*(x.gcd (listGcd xs))
    rw [ih,Nat.gcd_mul_left]

theorem primitive_list_gcd (xs : List Nat) (nz : listGcd xs ≠ 0) :
    listGcd (xs.map fun x => x/listGcd xs)=1 := by
  let g := listGcd xs
  have restored : (xs.map fun x => g*(x/g))=xs := by
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    exact Nat.mul_div_cancel' (list_gcd_dvd xs x hx)
  have eq := list_gcd_scale (xs.map fun x => x/g) g
  rw [List.map_map] at eq
  change listGcd (xs.map fun x => g*(x/g))=g*listGcd (xs.map fun x => x/g) at eq
  rw [restored] at eq
  change g=g*listGcd (xs.map fun x => x/g) at eq
  exact (mul_left_cancel₀ nz (show g*1=g*listGcd (xs.map fun x => x/g) by simpa using eq)).symm

theorem gcd_nonzero_of_member (xs : List Nat) (x : Nat) (hx : x ∈ xs) (nz : x ≠ 0) :
    listGcd xs ≠ 0 := by
  intro zero
  have d := list_gcd_dvd xs x hx
  rw [zero] at d
  exact nz (Nat.zero_dvd.mp d)

theorem primitive_square_gcd (xs : List Nat) (primitive : listGcd xs=1) :
    listGcd (xs.map fun x => x^2)=1 := by
  by_contra h
  obtain ⟨p,prime,divides⟩ := Nat.exists_prime_and_dvd h
  have all : ∀ x ∈ xs, p ∣ x := by
    intro x hx
    have d := divides.trans (list_gcd_dvd _ _ (List.mem_map_of_mem hx : x^2 ∈ xs.map (fun x => x^2)))
    rw [pow_two,prime.dvd_mul] at d
    exact d.elim id id
  have one := dvd_list_gcd xs p all
  rw [primitive] at one
  exact prime.ne_one (Nat.dvd_one.mp one)

theorem signed_divide_abs (x : Int) (g : Nat) :
    (divideSigned x g).natAbs=x.natAbs/g := by
  unfold divideSigned
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast]

theorem primitive_base_gcd (m : Model) (u : Nat) (nonempty : primitiveBase m u ≠ []) :
    baseDivisor (primitiveBase m u)=1 := by
  let rows := coefficientRows m u
  let xs := rows.map fun d => d.2.natAbs
  have has : rows ≠ [] := by
    intro empty
    exact nonempty (by simp [primitiveBase,rows,empty])
  have some : ∃ d ∈ rows, d.2 ≠ 0 := by
    cases h : rows with
    | nil => exact False.elim (has h)
    | cons d tail =>
      have listed : d ∈ rows := by simp [h]
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp listed
      exact ⟨(v,coeff m u v),List.mem_cons_self,bne_iff_ne.mp (List.mem_filter.mp hv).2⟩
  obtain ⟨d,hd,nz⟩ := some
  have pos := gcd_nonzero_of_member xs d.2.natAbs (List.mem_map_of_mem hd) (by simpa using nz)
  have eq : baseDivisor (primitiveBase m u)=listGcd (xs.map fun x => x/listGcd xs) := by
    unfold primitiveBase baseDivisor
    change listGcd ((rows.map fun d => (d.1,divideSigned d.2 (listGcd xs))).map fun d => d.2.natAbs)=_
    simp only [List.map_map,Function.comp_def,signed_divide_abs,xs]
  rw [eq]
  exact primitive_list_gcd xs pos

theorem zero_in_field_values (ws : List Int) : 0 ∈ fieldValues ws := by
  induction ws with
  | nil => simp [fieldValues]
  | cons w ws ih =>
    exact (extend_values_mem w (fieldValues ws) 0).mpr ⟨0,ih,Or.inl rfl⟩

theorem weight_in_field_values {ws : List Int} {w : Int} (mem : w ∈ ws) : w ∈ fieldValues ws := by
  induction ws with
  | nil => simp at mem
  | cons a ws ih =>
    apply (extend_values_mem a (fieldValues ws) w).mpr
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨0,zero_in_field_values ws,Or.inr (Or.inl (by ring))⟩
    · exact ⟨w,ih h,Or.inl rfl⟩

def integralSlope (rs : Ramps) (ws : List Int) : Nat :=
  (squareNum rs ws).natAbs/(fieldLimit ws)^2

theorem primitive_square_integral {rs : Ramps} {ws : List Int}
    (primitive : listGcd (ws.map Int.natAbs)=1) (fit : ReachableSquare rs ws) :
    ∀ x ∈ fieldValues ws, profile rs x.natAbs = -(integralSlope rs ws:Int)*x^2 := by
  let n := (squareNum rs ws).natAbs
  let d := (fieldLimit ws)^2
  have each : ∀ k ∈ ws.map Int.natAbs, d ∣ n*k^2 := by
    intro k hk
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
    have e := congrArg Int.natAbs (fit w (weight_in_field_values hw))
    have eq : d*(profile rs w.natAbs).natAbs=n*w.natAbs^2 := by
      simpa only [squareDen,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] using e
    exact ⟨_,eq.symm⟩
  have total : d ∣ n := by
    have common : d ∣ listGcd (((ws.map Int.natAbs).map fun k => k^2).map fun k => n*k) := by
      apply dvd_list_gcd
      intro y hy
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
      exact each w hw
    rwa [list_gcd_scale,primitive_square_gcd _ primitive,mul_one] at common
  intro x hx
  by_cases zero : fieldLimit ws=0
  · have absZero : x.natAbs=0 := by have b := values_bound ws hx; omega
    have zx : x=0 := by omega
    simp [zx,profile_zero]
  · have pos : 0 < (d:Int) := by
      have h : 0 < d := pow_pos (Nat.pos_of_ne_zero zero) _
      omega
    have numNonneg : 0 ≤ squareNum rs ws := by
      unfold squareNum
      have h := profile_nonpositive rs (fieldLimit ws)
      omega
    have eqN : squareNum rs ws=(d:Int)*(integralSlope rs ws:Int) := by
      have e := Nat.mul_div_cancel' total
      change d*integralSlope rs ws=n at e
      have cast : (d:Int)*(integralSlope rs ws:Int)=(n:Int) := by exact_mod_cast e
      unfold n at cast
      rw [Int.ofNat_natAbs_of_nonneg numNonneg] at cast
      exact cast.symm
    have e := fit x hx
    unfold FitsSquare at e
    rw [eqN] at e
    have den : squareDen ws=(d:Int) := by unfold squareDen d; push_cast; rfl
    rw [den] at e
    have sq : ((x.natAbs:Int))^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
    rw [sq] at e
    apply mul_left_cancel₀ (ne_of_gt pos)
    linarith only [e]

#print axioms primitive_list_gcd
#print axioms primitive_square_gcd
#print axioms primitive_base_gcd
#print axioms primitive_square_integral

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

