import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseZeroKey

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def denseFailureMagnitudes (ws : List Int) : List Nat :=
  (ws.filter fun w=>decide (2*smallerRadius ws w.natAbs+1<w.natAbs)).map Int.natAbs

def denseInitialMember (bad : List Nat) (w : Int) : Bool :=
  bad.all fun k=>decide (w.natAbs<k)

def denseInitialWeights (ws : List Int) : List Int :=
  ws.filter (denseInitialMember (denseFailureMagnitudes ws))

theorem dense_initial_member_iff (ws : List Int) (w : Int) :
    denseInitialMember (denseFailureMagnitudes ws) w=true↔
      ∀ v∈ws,v.natAbs≤w.natAbs→v.natAbs≤2*smallerRadius ws v.natAbs+1 := by
  simp only [denseInitialMember,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all v hv below
    by_contra notGood
    have bad : v.natAbs∈denseFailureMagnitudes ws := List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true_eq.mpr (by omega)⟩,rfl⟩
    have h := all _ bad
    omega
  · intro all k hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    obtain ⟨mem,bad⟩ := List.mem_filter.mp hv
    have failure := decide_eq_true_eq.mp bad
    by_contra no
    have good := all v mem (by omega)
    omega

theorem dense_initial_downward {ws : List Int} {v w : Int}
    (selected : denseInitialMember (denseFailureMagnitudes ws) w=true)
    (order : v.natAbs≤w.natAbs) :
    denseInitialMember (denseFailureMagnitudes ws) v=true := by
  apply (dense_initial_member_iff ws v).mpr
  intro u hu below
  exact (dense_initial_member_iff ws w).mp selected u hu (below.trans order)

theorem dense_initial_smaller {ws : List Int} {w : Int}
    (selected : denseInitialMember (denseFailureMagnitudes ws) w=true) :
    smallerRadius (denseInitialWeights ws) w.natAbs=smallerRadius ws w.natAbs := by
  unfold smallerRadius denseInitialWeights
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro v _
  by_cases small : v.natAbs<w.natAbs
  · have good := dense_initial_downward selected (Nat.le_of_lt small)
    simp [small,good]
  · simp [small]

theorem dense_initial_weights_dense (ws : List Int) : DenseTernaryWeights (denseInitialWeights ws) := by
  intro w mem
  have h : w∈ws ∧ denseInitialMember (denseFailureMagnitudes ws) w=true := List.mem_filter.mp mem
  rw [dense_initial_smaller h.2]
  exact (dense_initial_member_iff ws w).mp h.2 w h.1 le_rfl

theorem smaller_radius_sublist {xs ys : List Int} (sub : xs.Sublist ys) (k : Nat) :
    smallerRadius xs k ≤ smallerRadius ys k := by
  unfold smallerRadius fieldLimit
  have sum_le {as bs : List Nat} (p : as.Sublist bs) : as.sum≤bs.sum := by
    induction p with
    | slnil => rfl
    | cons a p ih => simp only [List.sum_cons]; omega
    | cons_cons a p ih => simp only [List.sum_cons]; omega
  exact sum_le ((sub.filter fun w=>decide (w.natAbs<k)).map Int.natAbs)
theorem dense_initial_contains_any_dense {xs ws : List Int} (sub : xs.Sublist ws) (fit : DenseTernaryWeights xs) :
    ∀ w∈xs,w∈denseInitialWeights ws := by
  intro w hw
  apply List.mem_filter.mpr
  refine ⟨sub.subset hw,?_⟩
  apply (dense_initial_member_iff ws w).mpr
  intro v hv below
  by_contra bad
  let k := v.natAbs
  let t := 2*smallerRadius ws k+1
  have gap : t<k := by unfold t k; omega
  have wR : w.natAbs≤fieldLimit xs := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem hw)
  have radius : k≤fieldLimit xs := below.trans wR
  let x := (fieldLimit xs:Int)-(t:Int)
  have bound : x.natAbs≤fieldLimit xs := by unfold x; omega
  have actual := dense_ternary_sufficient fit x bound
  have obstruction := ternary_deficit_gap xs k actual
  have le := smaller_radius_sublist sub k
  change (fieldLimit xs:Int)-x≤2*(smallerRadius xs k:Int) ∨ (k:Int)≤(fieldLimit xs:Int)-x at obstruction
  unfold x at obstruction
  unfold t at gap obstruction
  omega

def partialDenseZeroKeyTest (bad : List Nat) (v : JointPoint) : Bool :=
  (v.1==0) && denseInitialMember bad v.2

def partialDenseZeroKeySummary (vs : List JointPoint) : Nat×List JointPoint :=
  let ws := (zeroKeyRows vs).map Prod.snd
  let bad := denseFailureMagnitudes ws
  let test := partialDenseZeroKeyTest bad
  let zs := vs.filter test
  (fieldLimit (zs.map Prod.snd),vs.filter fun v=>!test v)

theorem zero_key_dense_dilation {zs rest vs : List JointPoint}
    (perm : (zs++rest).Perm vs) (zero : ∀ v∈zs,v.1=0)
    (fit : DenseTernaryWeights (zs.map Prod.snd)) (q x : Int) :
    pointScore vs q x↔∃ y,pointScore rest q y ∧ (x-y).natAbs≤fieldLimit (zs.map Prod.snd) := by
  have support := joint_support_perm perm
  have dense (y : Int) : y∈fieldValues (zs.map Prod.snd)↔y.natAbs≤fieldLimit (zs.map Prod.snd) :=
    (dense_ternary_check_exact _).mp ((dense_ternary_check_iff _).mpr fit) y
  have relation (p : JointPoint) : p∈jointSupport vs↔
      ∃ a∈jointSupport zs,∃ b∈jointSupport rest,p=jointAdd a b := by rw [← support,joint_support_append]
  constructor
  · intro actual
    obtain ⟨a,ha,b,hb,e⟩ := (relation (q,x)).mp (mem_joint_support.mpr actual)
    have az := (zero_key_point_score zs zero a.1 a.2).mp (mem_joint_support.mp ha)
    have qEq := congrArg Prod.fst e
    have xEq := congrArg Prod.snd e
    simp only [jointAdd] at qEq xEq
    have bkey : b.1=q := by omega
    have bfield : pointScore rest b.1 b.2 := mem_joint_support.mp hb
    rw [bkey] at bfield
    refine ⟨b.2,bfield,?_⟩
    rw [show x-b.2=a.2 by omega]
    exact (dense _).mp az.2
  · rintro ⟨y,hy,bound⟩
    have a : pointScore zs 0 (x-y) := (zero_key_point_score zs zero _ _).mpr ⟨rfl,(dense _).mpr bound⟩
    apply mem_joint_support.mp
    exact (relation (q,x)).mpr ⟨(0,x-y),mem_joint_support.mpr a,(q,y),mem_joint_support.mpr hy,
      by apply Prod.ext <;> simp [jointAdd]⟩

theorem partial_dense_zero_key_exact (vs : List JointPoint) (q x : Int) :
    pointScore vs q x↔∃ y,pointScore (partialDenseZeroKeySummary vs).2 q y ∧
      (x-y).natAbs≤(partialDenseZeroKeySummary vs).1 := by
  let ws := (zeroKeyRows vs).map Prod.snd
  let bad := denseFailureMagnitudes ws
  let test := partialDenseZeroKeyTest bad
  let zs := vs.filter test
  let rest := vs.filter fun v=>!test v
  have perm : (zs++rest).Perm vs := List.filter_append_perm _ _
  have zero : ∀ v∈zs,v.1=0 := by
    intro v mem
    have good := (List.mem_filter.mp mem).2
    simp only [test,partialDenseZeroKeyTest,Bool.and_eq_true] at good
    exact beq_iff_eq.mp good.1
  have eq : zs.map Prod.snd=denseInitialWeights ws := by
    unfold zs test ws bad denseInitialWeights zeroKeyRows partialDenseZeroKeyTest
    rw [List.filter_map,List.filter_filter]
    simp [ws,zeroKeyRows,Bool.and_comm]
  have fit : DenseTernaryWeights (zs.map Prod.snd) := by rw [eq]; exact dense_initial_weights_dense ws
  exact zero_key_dense_dilation perm zero fit q x

theorem partial_dense_zero_key_controls :
    partialDenseZeroKeySummary [(0,100),(0,4),(1,77),(0,1),(0,2),(0,90)]=
      (7,[(0,100),(1,77),(0,90)]) ∧
    partialDenseZeroKeySummary [(0,2),(1,4),(0,3)]=(0,[(0,2),(1,4),(0,3)]) := by decide

#print axioms dense_initial_weights_dense
#print axioms dense_initial_contains_any_dense
#print axioms zero_key_dense_dilation
#print axioms partial_dense_zero_key_exact
#print axioms partial_dense_zero_key_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective



