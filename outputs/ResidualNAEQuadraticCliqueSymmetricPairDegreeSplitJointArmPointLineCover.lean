import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPointMoments

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev JointLine := Int × (Int × Int)

def lineValue (l : JointLine) (p : JointPoint) : Int := l.1*p.1+l.2.1*p.2+l.2.2

def lineProduct (ls : List JointLine) (p : JointPoint) : Int :=
  (ls.map fun l => lineValue l p).prod

def weightedJointMoment (ps : List JointPoint) (weight : JointPoint → Int) (i j : Nat) : Int :=
  (ps.map fun p => weight p*jointMonomial p i j).sum

theorem weighted_unit_moment (ps : List JointPoint) (i j : Nat) :
    weightedJointMoment ps (fun _ => 1) i j=jointMoment ps i j := by
  simp [weightedJointMoment,jointMoment]

def consumeJointLine (d : Nat) (l : JointLine) (M : JointMomentTable) : JointMomentTable :=
  momentRectangle d (fun i j =>
    l.1*momentAt M (i+1) j+l.2.1*momentAt M i (j+1)+l.2.2*momentAt M i j)

theorem weighted_line_identity (ps : List JointPoint) (weight : JointPoint → Int)
    (l : JointLine) (i j : Nat) :
    weightedJointMoment ps (fun p => weight p*lineValue l p) i j =
      l.1*weightedJointMoment ps weight (i+1) j+
      l.2.1*weightedJointMoment ps weight i (j+1)+l.2.2*weightedJointMoment ps weight i j := by
  induction ps with
  | nil => simp [weightedJointMoment]
  | cons p ps ih =>
    simp only [weightedJointMoment,List.map_cons,List.sum_cons] at ih ⊢
    unfold lineValue jointMonomial at ih ⊢
    simp only [pow_succ] at ih ⊢
    linear_combination ih

theorem consume_joint_line_correct {ps : List JointPoint} {weight : JointPoint → Int}
    {d : Nat} {M : JointMomentTable}
    (fit : ∀ i j, i≤d+1 → j≤d+1 → momentAt M i j=weightedJointMoment ps weight i j)
    (l : JointLine) : ∀ i j, i≤d → j≤d →
      momentAt (consumeJointLine d l M) i j=weightedJointMoment ps (fun p => weight p*lineValue l p) i j := by
  intro i j hi hj
  rw [consumeJointLine,moment_rectangle_at d _ hi hj,weighted_line_identity,
    fit _ _ (by omega) (by omega),fit _ _ (by omega) (by omega),fit _ _ (by omega) (by omega)]

def consumeJointLines : List JointLine → JointMomentTable → JointMomentTable
  | [], M => M
  | l::ls, M => consumeJointLines ls (consumeJointLine ls.length l M)

theorem consume_joint_lines_correct (ls : List JointLine) (ps : List JointPoint)
    (weight : JointPoint → Int) (M : JointMomentTable)
    (fit : ∀ i j, i≤ls.length → j≤ls.length → momentAt M i j=weightedJointMoment ps weight i j) :
    momentAt (consumeJointLines ls M) 0 0 =
      (ps.map fun p => weight p*lineProduct ls p).sum := by
  induction ls generalizing weight M with
  | nil =>
    rw [consumeJointLines,fit 0 0 (by simp) (by simp)]
    simp [weightedJointMoment,jointMonomial,lineProduct]
  | cons l ls ih =>
    have next : ∀ i j, i≤ls.length → j≤ls.length →
        momentAt (consumeJointLine ls.length l M) i j=
          weightedJointMoment ps (fun p => weight p*lineValue l p) i j :=
      consume_joint_line_correct (fun i j hi hj => fit i j (by simpa using hi) (by simpa using hj)) l
    rw [consumeJointLines,ih _ _ next]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp [lineProduct,mul_assoc]

def lineCoverCheck (ls : List JointLine) (vs : List JointPoint) : Bool :=
  let both := ls++ls
  momentAt (consumeJointLines both (momentTable both.length vs)) 0 0 == 0

theorem line_cover_read (ls : List JointLine) (vs : List JointPoint) :
    momentAt (consumeJointLines (ls++ls) (momentTable (ls++ls).length vs)) 0 0 =
      ((jointPoints vs).map fun p => (lineProduct ls p)^2).sum := by
  rw [consume_joint_lines_correct (ls++ls) (jointPoints vs) (fun _ => 1) _
      (fun i j hi hj => by rw [weighted_unit_moment,moment_table_correct _ _ i j hi hj])]
  simp [lineProduct,List.map_append,List.prod_append,pow_two]

theorem sq_sum_zero_iff (ps : List JointPoint) (f : JointPoint → Int) :
    (ps.map fun p => (f p)^2).sum=0 ↔ ∀ p ∈ ps, f p=0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have nn : 0≤(ps.map fun p => (f p)^2).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      positivity
    simp only [List.map_cons,List.sum_cons,List.mem_cons,forall_eq_or_imp]
    constructor
    · intro eq
      have head : f p=0 := by nlinarith only [eq,nn,sq_nonneg (f p)]
      have tail : (ps.map fun p => (f p)^2).sum=0 := by rw [head] at eq; simpa using eq
      exact ⟨head,ih.mp tail⟩
    · rintro ⟨head,tail⟩
      simp [head,ih.mpr tail]

theorem line_product_zero (ls : List JointLine) (p : JointPoint) :
    lineProduct ls p=0 ↔ ∃ l ∈ ls, lineValue l p=0 := by
  induction ls with
  | nil => simp [lineProduct]
  | cons l ls ih => simp [lineProduct,mul_eq_zero]

theorem line_cover_exact (ls : List JointLine) (vs : List JointPoint) :
    lineCoverCheck ls vs=true ↔ ∀ p ∈ jointPoints vs, ∃ l ∈ ls,lineValue l p=0 := by
  unfold lineCoverCheck
  rw [beq_iff_eq,line_cover_read,sq_sum_zero_iff]
  simp only [line_product_zero]

private def twoAxes : List JointLine := [(1,0,0),(0,1,0)]

theorem line_cover_controls :
    lineCoverCheck [(0,1,0)] ((List.range 12).map fun i => (((2^i:Nat):Int),0))=true ∧
    lineCoverCheck twoAxes [(1,0),(0,1)]=false ∧
    lineCoverCheck twoAxes [(1,0),(2,0)]=true := by decide

#print axioms consume_joint_lines_correct
#print axioms line_cover_exact
#print axioms line_cover_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

