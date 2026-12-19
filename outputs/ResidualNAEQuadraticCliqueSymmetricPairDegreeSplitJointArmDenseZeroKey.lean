import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseTernaryBlock

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem joint_add_comm (a b : JointPoint) : jointAdd a b=jointAdd b a := by
  apply Prod.ext <;> simp [jointAdd,add_comm]

theorem joint_support_perm {vs us : List JointPoint} (perm : vs.Perm us) :
    jointSupport vs=jointSupport us := by
  induction perm with
  | nil => rfl
  | cons a p ih => rw [joint_support_cons,joint_support_cons,ih]
  | swap a b rest =>
    ext p
    have move (a b : JointPoint) : p∈jointSupport (a::b::rest)→p∈jointSupport (b::a::rest) := by
      intro h
      change p∈jointSupport ([a]++(b::rest)) at h
      obtain ⟨x,hx,y,hy,eq⟩ := (joint_support_append [a] (b::rest) p).mp h
      change y∈jointSupport ([b]++rest) at hy
      obtain ⟨z,hz,t,ht,read⟩ := (joint_support_append [b] rest y).mp hy
      change p∈jointSupport ([b]++(a::rest))
      refine (joint_support_append [b] (a::rest) p).mpr ⟨z,hz,jointAdd x t,?_,?_⟩
      · exact (joint_support_append [a] rest _).mpr ⟨x,hx,t,ht,rfl⟩
      · rw [eq,read,← joint_add_assoc,joint_add_comm x z,joint_add_assoc]
    exact ⟨move _ _,move _ _⟩
  | trans p q ihP ihQ => exact ihP.trans ihQ

theorem zero_key_point_score (vs : List JointPoint) (zero : ∀ v∈vs,v.1=0) (q x : Int) :
    pointScore vs q x↔q=0 ∧ x∈fieldValues (vs.map Prod.snd) := by
  induction vs generalizing q x with
  | nil => simp [pointScore,jointPoints,fieldValues,Prod.mk.injEq]
  | cons v vs ih =>
    have z := zero v List.mem_cons_self
    have tail := fun w (hw : w∈vs)=>zero w (List.mem_cons_of_mem _ hw)
    rw [point_score_cons]
    simp only [ih tail,z,sub_zero,add_zero,List.map_cons,fieldValues,extend_values_mem]
    constructor
    · rintro (⟨eq,h⟩ | ⟨eq,h⟩ | ⟨eq,h⟩)
      · exact ⟨eq,x,h,Or.inl rfl⟩
      · exact ⟨eq,x-v.2,h,Or.inr (Or.inl (by omega))⟩
      · exact ⟨eq,x+v.2,h,Or.inr (Or.inr (by omega))⟩
    · rintro ⟨eq,y,hy,rfl | rfl | rfl⟩
      · exact Or.inl ⟨eq,hy⟩
      · exact Or.inr (Or.inl ⟨eq,by simpa using hy⟩)
      · exact Or.inr (Or.inr ⟨eq,by simpa using hy⟩)

def zeroKeyRows (vs : List JointPoint) : List JointPoint := vs.filter fun v=>v.1==0

def nonzeroKeyRows (vs : List JointPoint) : List JointPoint := vs.filter fun v=>!(v.1==0)

def denseZeroKeySummary (vs : List JointPoint) : Option (Nat×List JointPoint) :=
  let ws := (zeroKeyRows vs).map Prod.snd
  if denseTernaryCheck ws then some (fieldLimit ws,nonzeroKeyRows vs) else none

theorem dense_zero_key_summary_exact {vs : List JointPoint} {radius : Nat} {rest : List JointPoint}
    (hit : denseZeroKeySummary vs=some (radius,rest)) (q x : Int) :
    pointScore vs q x↔∃ y,pointScore rest q y ∧ (x-y).natAbs≤radius := by
  let zs := zeroKeyRows vs
  let ws := zs.map Prod.snd
  have checked : denseTernaryCheck ws=true := by
    cases h : denseTernaryCheck ws
    · simp [denseZeroKeySummary,ws,zs,h] at hit
    · rfl
  have eq : (fieldLimit ws,nonzeroKeyRows vs)=(radius,rest) := by
    simpa [denseZeroKeySummary,ws,zs,checked] using hit
  have radiusEq : fieldLimit ws=radius := congrArg Prod.fst eq
  have restEq : nonzeroKeyRows vs=rest := congrArg Prod.snd eq
  have perm : (zs++nonzeroKeyRows vs).Perm vs := List.filter_append_perm _ _
  have support := joint_support_perm perm
  have zero : ∀ v∈zs,v.1=0 := by
    intro v mem
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  have dense (y : Int) : y∈fieldValues ws↔y.natAbs≤radius := by
    rw [← radiusEq]
    exact (dense_ternary_check_exact ws).mp checked y
  have relation (p : JointPoint) : p∈jointSupport vs↔
      ∃ a∈jointSupport zs,∃ b∈jointSupport rest,p=jointAdd a b := by
    rw [← support,joint_support_append,restEq]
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

theorem dense_zero_key_controls :
    denseZeroKeySummary [(1,900),(0,8),(0,1),(0,4),(0,2),(2,17)]=some (15,[(1,900),(2,17)]) ∧
    denseZeroKeySummary [(0,4),(0,1),(2,17)]=none := by decide

#print axioms joint_support_perm
#print axioms dense_zero_key_summary_exact
#print axioms dense_zero_key_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

