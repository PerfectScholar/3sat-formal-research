import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPointLineCover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def jointRadius (vs : List JointPoint) : Nat :=
  (vs.map fun v => max v.1.natAbs v.2.natAbs).sum

theorem joint_points_length (vs : List JointPoint) :
    (jointPoints vs).length=3^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [jointPoints,ih,pow_succ]
    omega

theorem joint_point_radius (vs : List JointPoint) {p : JointPoint}
    (hp : p ∈ jointPoints vs) : p.1.natAbs≤jointRadius vs ∧ p.2.natAbs≤jointRadius vs := by
  induction vs generalizing p with
  | nil =>
    have z : p=(0,0) := by simpa [jointPoints] using hp
    simp [z,jointRadius]
  | cons v vs ih =>
    simp only [jointPoints,List.mem_append,List.mem_map] at hp
    change _ ≤ max v.1.natAbs v.2.natAbs+jointRadius vs ∧
      _ ≤ max v.1.natAbs v.2.natAbs+jointRadius vs
    rcases hp with (mem | ⟨x,mem,rfl⟩) | ⟨x,mem,rfl⟩
    · have old := ih mem
      omega
    · have old := ih mem
      have a := Int.natAbs_add_le v.1 x.1
      have b := Int.natAbs_add_le v.2 x.2
      change (v.1+x.1).natAbs≤_ ∧ (v.2+x.2).natAbs≤_
      omega
    · have old := ih mem
      have a := Int.natAbs_add_le (-v.1) x.1
      have b := Int.natAbs_add_le (-v.2) x.2
      simp only [Int.natAbs_neg] at a b
      change (-v.1+x.1).natAbs≤_ ∧ (-v.2+x.2).natAbs≤_
      omega

theorem list_sum_natAbs_bound (xs : List Int) (B : Nat)
    (bounded : ∀ x ∈ xs, x.natAbs≤B) : xs.sum.natAbs≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bounded x List.mem_cons_self
    have tail := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have tri := Int.natAbs_add_le x xs.sum
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem monomial_magnitude (p : JointPoint) (i j W : Nat)
    (h : p.1.natAbs≤W ∧ p.2.natAbs≤W) :
    (jointMonomial p i j).natAbs≤W^(i+j) := by
  unfold jointMonomial
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h.1 _) (Nat.pow_le_pow_left h.2 _)

theorem weighted_moment_magnitude (vs : List JointPoint) (weight : JointPoint → Int) (K i j : Nat)
    (bounded : ∀ p ∈ jointPoints vs, (weight p).natAbs≤K) :
    (weightedJointMoment (jointPoints vs) weight i j).natAbs≤
      3^vs.length*(K*jointRadius vs^(i+j)) := by
  unfold weightedJointMoment
  have bound := list_sum_natAbs_bound ((jointPoints vs).map fun p => weight p*jointMonomial p i j)
      (K*jointRadius vs^(i+j)) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (bounded p hp) (monomial_magnitude p i j _ (joint_point_radius vs hp)))
  simpa only [List.length_map,joint_points_length] using bound

theorem line_magnitude (l : JointLine) (p : JointPoint) (C W : Nat)
    (coef : l.1.natAbs≤C ∧ l.2.1.natAbs≤C ∧ l.2.2.natAbs≤C)
    (point : p.1.natAbs≤W ∧ p.2.natAbs≤W) :
    (lineValue l p).natAbs≤C*(2*W+1) := by
  unfold lineValue
  have tri := Int.natAbs_add_le (l.1*p.1+l.2.1*p.2) l.2.2
  have inner := Int.natAbs_add_le (l.1*p.1) (l.2.1*p.2)
  rw [Int.natAbs_mul,Int.natAbs_mul] at inner
  have a := Nat.mul_le_mul coef.1 point.1
  have b := Nat.mul_le_mul coef.2.1 point.2
  nlinarith only [tri,inner,a,b,coef.2.2]

theorem line_product_magnitude (ls : List JointLine) (p : JointPoint) (C W : Nat)
    (coef : ∀ l ∈ ls, l.1.natAbs≤C ∧ l.2.1.natAbs≤C ∧ l.2.2.natAbs≤C)
    (point : p.1.natAbs≤W ∧ p.2.natAbs≤W) :
    (lineProduct ls p).natAbs≤(C*(2*W+1))^ls.length := by
  induction ls with
  | nil => simp [lineProduct]
  | cons l ls ih =>
    change (lineValue l p*lineProduct ls p).natAbs≤(C*(2*W+1))^(ls.length+1)
    rw [Int.natAbs_mul,pow_succ,mul_comm ((C*(2*W+1))^ls.length)]
    exact Nat.mul_le_mul (line_magnitude l p C W (coef l List.mem_cons_self) point)
      (ih (fun x hx => coef x (List.mem_cons_of_mem _ hx)))

theorem consumed_moment_bound (vs : List JointPoint) (ls : List JointLine) (C i j : Nat)
    (coef : ∀ l ∈ ls, l.1.natAbs≤C ∧ l.2.1.natAbs≤C ∧ l.2.2.natAbs≤C) :
    (weightedJointMoment (jointPoints vs) (lineProduct ls) i j).natAbs≤
      3^vs.length*((C*(2*jointRadius vs+1))^ls.length*jointRadius vs^(i+j)) := by
  apply weighted_moment_magnitude
  intro p hp
  exact line_product_magnitude ls p C _ coef (joint_point_radius vs hp)

theorem consumed_moment_binary_bound (vs : List JointPoint) (ls : List JointLine) (b i j : Nat)
    (rad : jointRadius vs≤2^b)
    (coef : ∀ l ∈ ls, l.1.natAbs≤2^b ∧ l.2.1.natAbs≤2^b ∧ l.2.2.natAbs≤2^b) :
    (weightedJointMoment (jointPoints vs) (lineProduct ls) i j).natAbs≤
      2^(2*vs.length+(2*b+2)*ls.length+b*(i+j)) := by
  have pointCount : 3^vs.length≤2^(2*vs.length) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have pos : 0<(2:Nat)^b := pow_pos (by decide) _
  have span : 2*jointRadius vs+1≤4*2^b := by omega
  have line : 2^b*(2*jointRadius vs+1)≤2^(2*b+2) := by
    calc
      _ ≤ 2^b*(4*2^b) := Nat.mul_le_mul_left _ span
      _ = 2^(2*b+2) := by
        rw [show 2*b+2=b+(2+b) by omega,pow_add,pow_add]
        rfl
  have products : (2^b*(2*jointRadius vs+1))^ls.length≤2^((2*b+2)*ls.length) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left line _
  have powers : jointRadius vs^(i+j)≤2^(b*(i+j)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left rad _
  have bound := consumed_moment_bound vs ls (2^b) i j coef
  have mult := Nat.mul_le_mul pointCount (Nat.mul_le_mul products powers)
  apply bound.trans
  refine mult.trans ?_
  rw [pow_add,pow_add,mul_assoc]

#print axioms joint_points_length
#print axioms joint_point_radius
#print axioms weighted_moment_magnitude
#print axioms consumed_moment_bound
#print axioms consumed_moment_binary_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

