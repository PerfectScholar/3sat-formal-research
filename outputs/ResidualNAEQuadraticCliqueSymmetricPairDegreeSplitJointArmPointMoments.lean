import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAffineGridCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open scoped BigOperators
set_option maxHeartbeats 3500000

abbrev JointPoint := Int × Int

def jointAdd (p q : JointPoint) : JointPoint := (p.1+q.1,p.2+q.2)
def jointNeg (p : JointPoint) : JointPoint := (-p.1,-p.2)

def jointPoints : List JointPoint → List JointPoint
  | [] => [(0,0)]
  | v::vs => let ps := jointPoints vs
    ps ++ ps.map (jointAdd v) ++ ps.map (jointAdd (jointNeg v))

def jointMonomial (p : JointPoint) (i j : Nat) : Int := p.1^i*p.2^j

def jointMoment (ps : List JointPoint) (i j : Nat) : Int :=
  (ps.map fun p => jointMonomial p i j).sum

def shiftCoefficient (v : JointPoint) (i j a b : Nat) : Int :=
  (i.choose a:Int)*(j.choose b:Int)*v.1^(i-a)*v.2^(j-b)

theorem joint_monomial_shift (p v : JointPoint) (i j : Nat) :
    jointMonomial (jointAdd v p) i j =
      ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        shiftCoefficient v i j a b * jointMonomial p a b := by
  unfold jointMonomial jointAdd
  rw [add_comm v.1 p.1,add_comm v.2 p.2,add_pow,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold shiftCoefficient
  ring

theorem moment_shift (ps : List JointPoint) (v : JointPoint) (i j : Nat) :
    jointMoment (ps.map (jointAdd v)) i j =
      ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        shiftCoefficient v i j a b*jointMoment ps a b := by
  induction ps with
  | nil => simp [jointMoment]
  | cons p ps ih =>
    change jointMonomial (jointAdd v p) i j + jointMoment (ps.map (jointAdd v)) i j=_
    rw [joint_monomial_shift,ih]
    simp only [jointMoment,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]

abbrev JointMomentTable := List (List Int)

def momentAt (M : JointMomentTable) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

def momentRectangle (d : Nat) (f : Nat → Nat → Int) : JointMomentTable :=
  (List.range (d+1)).map fun i => (List.range (d+1)).map fun j => f i j

theorem moment_rectangle_at (d : Nat) (f : Nat → Nat → Int) {i j : Nat}
    (hi : i≤d) (hj : j≤d) : momentAt (momentRectangle d f) i j=f i j := by
  unfold momentAt momentRectangle List.getD
  simp [show i<d+1 by omega,show j<d+1 by omega]

def shiftRead (M : JointMomentTable) (v : JointPoint) (i j : Nat) : Int :=
  ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
    shiftCoefficient v i j a b*momentAt M a b

def momentUpdate (d : Nat) (v : JointPoint) (M : JointMomentTable) : JointMomentTable :=
  momentRectangle d (fun i j => momentAt M i j+shiftRead M v i j+shiftRead M (jointNeg v) i j)

def momentTable (d : Nat) : List JointPoint → JointMomentTable
  | [] => momentRectangle d (fun i j => if i=0 ∧ j=0 then 1 else 0)
  | v::vs => momentUpdate d v (momentTable d vs)

theorem shift_read_correct {M : JointMomentTable} {ps : List JointPoint} {d : Nat}
    (fit : ∀ a b, a≤d → b≤d → momentAt M a b=jointMoment ps a b)
    (v : JointPoint) {i j : Nat} (hi : i≤d) (hj : j≤d) :
    shiftRead M v i j=jointMoment (ps.map (jointAdd v)) i j := by
  rw [moment_shift]
  unfold shiftRead
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [fit a b (by have h:=Finset.mem_range.mp ha; omega) (by have h:=Finset.mem_range.mp hb; omega)]

theorem moment_table_correct (d : Nat) (vs : List JointPoint) :
    ∀ i j, i≤d → j≤d → momentAt (momentTable d vs) i j=jointMoment (jointPoints vs) i j := by
  induction vs with
  | nil =>
    intro i j hi hj
    rw [momentTable,moment_rectangle_at d _ hi hj]
    cases i <;> cases j <;> simp [jointPoints,jointMoment,jointMonomial]
  | cons v vs ih =>
    intro i j hi hj
    rw [momentTable,momentUpdate,moment_rectangle_at d _ hi hj,ih i j hi hj,
      shift_read_correct ih v hi hj,shift_read_correct ih (jointNeg v) hi hj]
    simp [jointPoints,jointMoment,List.map_append,List.sum_append,add_assoc]

theorem moment_table_rows (d : Nat) (vs : List JointPoint) :
    (momentTable d vs).length=d+1 ∧ ∀ row ∈ momentTable d vs, row.length=d+1 := by
  have rect (f : Nat → Nat → Int) :
      (momentRectangle d f).length=d+1 ∧
      ∀ row ∈ momentRectangle d f, row.length=d+1 := by
    constructor
    · simp [momentRectangle]
    · intro row hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      simp
  cases vs with
  | nil => exact rect _
  | cons v vs => exact rect _

#print axioms joint_monomial_shift
#print axioms moment_table_correct
#print axioms moment_table_rows

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

