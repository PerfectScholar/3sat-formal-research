import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmProfileConcavity
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPrimitiveSquare

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

abbrev PivotRequest := Ramps × (Int × List Int)

def pivotScale (ws : List Int) : Int := if fieldLimit ws=0 then 1 else 2*(fieldLimit ws:Int)^2

def pivotBase (rs : Ramps) (ws : List Int) : Int := 2*signedProfile rs (fieldLimit ws:Int)

def pivotCross (rs : Ramps) (p : Int) (ws : List Int) : Int :=
  (fieldLimit ws:Int)*(signedProfile rs (p+(fieldLimit ws:Int))-signedProfile rs (p-(fieldLimit ws:Int)))

def pivotDiag (rs : Ramps) (p : Int) (ws : List Int) : Int := pivotScale ws*signedProfile rs p

def pivotQuad (rs : Ramps) (p : Int) (ws : List Int) (x h : Int) : Int :=
  pivotBase rs ws*h^2+pivotCross rs p ws*x*h+pivotDiag rs p ws*x^2

def PivotFits (rs : Ramps) (p : Int) (ws : List Int) : Prop :=
  ∀ h ∈ fieldValues ws, ∀ x, SpinValue x →
    pivotScale ws*signedProfile rs (p*x+h)=pivotQuad rs p ws x h

def pivotPointCheck (rs : Ramps) (p : Int) (ws : List Int) (h : Int) : Bool :=
  (pivotScale ws*signedProfile rs h == pivotQuad rs p ws 0 h) &&
    (pivotScale ws*signedProfile rs (p+h) == pivotQuad rs p ws 1 h)

def midpointCheck (rs : Ramps) (p r : Int) : Bool :=
  (signedProfile rs (p-r)+signedProfile rs (p+r)) == 2*signedProfile rs p

def pivotCheck (q : PivotRequest) : Bool :=
  let rs := q.1
  let p := q.2.1
  let ws := q.2.2
  if fieldLimit ws=0 then true
  else if squareNum rs ws=0 then midpointCheck rs p (fieldLimit ws:Int)
  else (cappedValues (reachCap rs) ws).elim false (fun xs => xs.all (pivotPointCheck rs p ws))

theorem pivot_scale_positive (ws : List Int) : 0 < pivotScale ws := by
  unfold pivotScale
  split
  · decide
  · positivity

theorem pivot_fits_two_states (rs : Ramps) (p : Int) (ws : List Int) :
    PivotFits rs p ws ↔ ∀ h ∈ fieldValues ws, pivotPointCheck rs p ws h=true := by
  constructor
  · intro fit h hh
    have zero := fit h hh 0 (by simp [SpinValue])
    have one := fit h hh 1 (by simp [SpinValue])
    simpa [pivotPointCheck,Bool.and_eq_true] using And.intro zero one
  · intro fit h hh x valid
    rcases valid with rfl | rfl | rfl
    · have e := fit (-h) (field_values_neg ws hh)
      simp only [pivotPointCheck,Bool.and_eq_true,beq_iff_eq] at e
      have eqArg : p*(-1)+h=-(p+ -h) := by ring
      rw [eqArg,signed_profile_even,e.2]
      unfold pivotQuad
      ring
    · have e := fit h hh
      simp only [pivotPointCheck,Bool.and_eq_true,beq_iff_eq] at e
      simpa using e.1
    · have e := fit h hh
      simp only [pivotPointCheck,Bool.and_eq_true,beq_iff_eq] at e
      simpa using e.2

theorem zero_limit_pivot (rs : Ramps) (p : Int) (ws : List Int) (zero : fieldLimit ws=0) :
    PivotFits rs p ws := by
  intro h hh x valid
  have absZero : h.natAbs=0 := by have b := values_bound ws hh; omega
  have hz : h=0 := by omega
  subst h
  rcases valid with rfl | rfl | rfl <;>
    simp [pivotScale,pivotQuad,pivotBase,pivotCross,pivotDiag,zero,signedProfile,profile_zero,Int.natAbs_neg]

theorem inactive_pivot_square {rs : Ramps} {p : Int} {ws : List Int} (nonzero : fieldLimit ws≠0)
    (fit : PivotFits rs p ws) : ReachableSquare rs ws := by
  intro h hh
  have eq := fit h hh 0 (by simp [SpinValue])
  simp only [mul_zero,zero_add,pivotQuad,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
  unfold pivotScale pivotBase signedProfile at eq
  simp only [nonzero,ite_false,Int.natAbs_natCast] at eq
  unfold FitsSquare squareDen squareNum
  have sq : (h.natAbs:Int)^2=h^2 := by rw [Int.natCast_natAbs,sq_abs]
  rw [sq]
  linarith only [eq]

theorem midpoint_necessary {rs : Ramps} {p : Int} {ws : List Int} (_nonzero : fieldLimit ws≠0)
    (fit : PivotFits rs p ws) (zero : squareNum rs ws=0) :
    midpointCheck rs p (fieldLimit ws:Int)=true := by
  let r : Int := fieldLimit ws
  have plus := fit r (limit_in_values ws) 1 (by simp [SpinValue])
  have minus := fit (-r) (field_values_neg ws (limit_in_values ws)) 1 (by simp [SpinValue])
  have base : pivotBase rs ws=0 := by
    unfold pivotBase signedProfile
    simp only [Int.natAbs_natCast]
    unfold squareNum at zero
    omega
  simp only [mul_one,pivotQuad,base,zero_mul,zero_add,one_pow] at plus minus
  have e : pivotScale ws*(signedProfile rs (p-r)+signedProfile rs (p+r)) =
      pivotScale ws*(2*signedProfile rs p) := by
    unfold pivotDiag at plus minus
    rw [sub_eq_add_neg]
    linarith only [plus,minus]
  exact beq_iff_eq.mpr (mul_left_cancel₀ (ne_of_gt (pivot_scale_positive ws)) e)

theorem zero_slope_pivot {rs : Ramps} {p : Int} {ws : List Int} (nonzero : fieldLimit ws≠0)
    (zero : squareNum rs ws=0) (check : midpointCheck rs p (fieldLimit ws:Int)=true) :
    PivotFits rs p ws := by
  rw [pivot_fits_two_states]
  intro h hh
  have range := values_bound ws hh
  have nonpos := profile_nonpositive rs h.natAbs
  have lower := profile_antitone rs range
  unfold squareNum at zero
  have value : signedProfile rs h=0 := by unfold signedProfile; omega
  have lohi : -((fieldLimit ws:Int)) ≤ h ∧ h ≤ (fieldLimit ws:Int) := by
    have c : (h.natAbs:Int) ≤ (fieldLimit ws:Int) := by exact_mod_cast range
    rw [Int.natCast_natAbs,abs_le] at c
    exact c
  have line := midpoint_double rs p (fieldLimit ws:Int) h lohi.1 lohi.2 (beq_iff_eq.mp check)
  have base : pivotBase rs ws=0 := by
    simp only [pivotBase,signedProfile,Int.natAbs_natCast]
    omega
  simp only [pivotPointCheck,Bool.and_eq_true,beq_iff_eq]
  constructor
  · simp [value,pivotQuad,base]
  · simp only [pivotQuad,base,zero_mul,zero_add,one_pow,mul_one,pivotCross,pivotDiag,pivotScale,nonzero,ite_false]
    have multiplied := congrArg (fun v : Int => (fieldLimit ws:Int)*v) line
    linarith only [multiplied]

theorem pivot_check_exact (q : PivotRequest) :
    pivotCheck q=true ↔ PivotFits q.1 q.2.1 q.2.2 := by
  rcases q with ⟨rs,p,ws⟩
  by_cases empty : fieldLimit ws=0
  · simp [pivotCheck,empty,zero_limit_pivot rs p ws empty]
  · by_cases zero : squareNum rs ws=0
    · simp only [pivotCheck,empty,ite_false,zero,ite_true]
      exact ⟨zero_slope_pivot empty zero,fun fit => midpoint_necessary empty fit zero⟩
    · simp only [pivotCheck,empty,ite_false,zero]
      cases cap : cappedValues (reachCap rs) ws with
      | none =>
        simp only [Option.elim_none,Bool.false_eq_true,false_iff]
        intro fit
        have fit' : ReachableSquare rs ws := inactive_pivot_square (p:=p) empty fit
        have h := (reachable_check_exact (rs,ws)).mpr fit'
        simp [reachableCheck,zero,cap] at h
      | some xs =>
        have eq : xs=fieldValues ws := by
          rw [capped_values_exact] at cap
          split at cap <;> simp_all
        subst xs
        simp only [Option.elim_some,List.all_eq_true]
        exact (pivot_fits_two_states rs p ws).symm

theorem canonical_pivot_fit (rs : Ramps) (p : Int) (ws : List Int) :
    (∃ den a b c : Int, den≠0 ∧
      ∀ h ∈ fieldValues ws, ∀ x, SpinValue x →
        den*signedProfile rs (p*x+h)=a*h^2+b*x*h+c*x^2) ↔ PivotFits rs p ws := by
  constructor
  · rintro ⟨den,a,b,c,nz,fit⟩
    by_cases empty : fieldLimit ws=0
    · exact zero_limit_pivot rs p ws empty
    let r : Int := fieldLimit ws
    have one : SpinValue 1 := by simp [SpinValue]
    have zero : SpinValue 0 := by simp [SpinValue]
    have base := fit r (limit_in_values ws) 0 zero
    have diag := fit 0 (zero_in_field_values ws) 1 one
    have plus := fit r (limit_in_values ws) 1 one
    have minus := fit (-r) (field_values_neg ws (limit_in_values ws)) 1 one
    norm_num at base diag plus minus
    have cross : den*(signedProfile rs (p+r)-signedProfile rs (p-r))=2*b*r := by
      rw [sub_eq_add_neg p r]
      linarith only [plus,minus]
    intro h hh x valid
    have original := fit h hh x valid
    have same : den*(pivotScale ws*signedProfile rs (p*x+h)) =
        den*pivotQuad rs p ws x h := by
      simp only [pivotScale,pivotQuad,pivotBase,pivotCross,pivotDiag,empty,ite_false]
      change den*(2*r^2*signedProfile rs (p*x+h)) =
        den*(2*signedProfile rs r*h^2+r*(signedProfile rs (p+r)-signedProfile rs (p-r))*x*h+
          2*r^2*signedProfile rs p*x^2)
      linear_combination (2*r^2)*original-2*h^2*base-r*x*h*cross-2*r^2*x^2*diag
    exact mul_left_cancel₀ nz same
  · intro fit
    exact ⟨pivotScale ws,pivotBase rs ws,pivotCross rs p ws,pivotDiag rs p ws,
      ne_of_gt (pivot_scale_positive ws),fit⟩

theorem pivot_controls :
    pivotCheck ([(1,1),(3,1)],1,[2,2]) = true ∧
    reachableCheck ([(1,1),(3,1)],[1,2,2]) = false ∧
    pivotCheck ([(1,1),(3,2)],1,[2,2]) = false ∧
    pivotCheck ([(7,1)],10,[1,1,1]) = true ∧
    pivotCheck ([(8,1)],10,[1,1,1]) = false := by decide

#print axioms pivot_fits_two_states
#print axioms zero_slope_pivot
#print axioms pivot_check_exact
#print axioms canonical_pivot_fit
#print axioms pivot_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

