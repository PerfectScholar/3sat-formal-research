import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeHull

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def latticeResidues (d : Nat) (vs : List JointPoint) : List Int :=
  vs.map fun v=>v.2%(d:Int)

def latticeRadius (d : Nat) (vs : List JointPoint) : Nat := fieldLimit (latticeResidues d vs)

def latticeBase (b : Nat) : Int := 2*(b:Int)+1

def latticePack (b : Nat) (q r : Int) : Int := latticeBase b*q+r

def latticeKeyQuotient (b : Nat) (k : Int) : Int := (k+(b:Int))/latticeBase b

def latticeKeyResidue (b : Nat) (k : Int) : Int := k-latticeBase b*latticeKeyQuotient b k

def latticePackedVectors (d b : Nat) (vs : List JointPoint) : List JointPoint :=
  vs.map fun v=>(latticePack b v.1 (v.2%(d:Int)),v.2/(d:Int))

theorem lattice_pack_decode (b : Nat) (q r : Int) (bound : r.natAbs≤b) :
    latticeKeyQuotient b (latticePack b q r)=q ∧ latticeKeyResidue b (latticePack b q r)=r := by
  have positive : 0<latticeBase b := by unfold latticeBase; omega
  have quo : latticeKeyQuotient b (latticePack b q r)=q := by
    unfold latticeKeyQuotient latticePack
    apply (Int.ediv_eq_iff_of_pos positive).mpr
    unfold latticeBase at *
    constructor <;> nlinarith only [show -(b:Int)≤r by omega,show r≤(b:Int) by omega]
  refine ⟨quo,?_⟩
  unfold latticeKeyResidue
  rw [quo]
  unfold latticePack
  ring

theorem lattice_split_value (d : Nat) (h : Int) :
    latticeField d (h%(d:Int)) (h/(d:Int))=h := by
  unfold latticeField
  have bal := Int.emod_add_mul_ediv h (d:Int)
  omega

theorem lattice_pack_plus (b : Nat) (q r x y : Int) :
    latticePack b (q+x) (r+y)=latticePack b q r+latticePack b x y := by
  unfold latticePack
  ring

theorem lattice_pack_minus (b : Nat) (q r x y : Int) :
    latticePack b (q-x) (r-y)=latticePack b q r-latticePack b x y := by
  unfold latticePack
  ring

theorem lattice_field_plus (d : Nat) (r x y z : Int) :
    latticeField d (r+y) (x+z)=latticeField d r x+latticeField d y z := by
  unfold latticeField
  ring

theorem lattice_field_minus (d : Nat) (r x y z : Int) :
    latticeField d (r-y) (x-z)=latticeField d r x-latticeField d y z := by
  unfold latticeField
  ring

theorem lattice_point_forward (d b : Nat) (vs : List JointPoint) {k x : Int}
    (hit : pointScore (latticePackedVectors d b vs) k x) :
    ∃ q r,k=latticePack b q r ∧ r∈fieldValues (latticeResidues d vs) ∧
      pointScore vs q (latticeField d r x) := by
  induction vs generalizing k x with
  | nil =>
    have eq : k=0 ∧ x=0 := by simpa [latticePackedVectors,pointScore,jointPoints,Prod.mk.injEq] using hit
    rcases eq with ⟨rfl,rfl⟩
    exact ⟨0,0,by simp [latticePack],by simp [latticeResidues,fieldValues],by simp [pointScore,jointPoints,latticeField]⟩
  | cons v vs ih =>
    let r0 := v.2%(d:Int)
    let u0 := v.2/(d:Int)
    let k0 := latticePack b v.1 r0
    have split : latticeField d r0 u0=v.2 := lattice_split_value d v.2
    change pointScore ((k0,u0)::latticePackedVectors d b vs) k x at hit
    rcases (point_score_cons (k0,u0) _ k x).mp hit with h | h | h
    · obtain ⟨q,r,eq,residue,actual⟩ := ih h
      refine ⟨q,r,eq,?_,(point_score_cons v vs _ _).mpr (Or.inl actual)⟩
      exact (extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inl rfl⟩
    · obtain ⟨q,r,eq,residue,actual⟩ := ih h
      refine ⟨q+v.1,r+r0,?_,?_,?_⟩
      · rw [lattice_pack_plus]
        change k-k0=latticePack b q r at eq
        omega
      · exact (extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inr (Or.inl rfl)⟩
      · apply (point_score_cons v vs _ _).mpr
        right; left
        rw [show q+v.1-v.1=q by ring,
          show latticeField d (r+r0) x-v.2=latticeField d r (x-u0) by
            rw [← split]
            unfold latticeField
            ring]
        exact actual
    · obtain ⟨q,r,eq,residue,actual⟩ := ih h
      refine ⟨q-v.1,r-r0,?_,?_,?_⟩
      · rw [lattice_pack_minus]
        change k+k0=latticePack b q r at eq
        omega
      · exact (extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inr (Or.inr rfl)⟩
      · apply (point_score_cons v vs _ _).mpr
        right; right
        rw [show q-v.1+v.1=q by ring,
          show latticeField d (r-r0) x+v.2=latticeField d r (x+u0) by
            rw [← split]
            unfold latticeField
            ring]
        exact actual

theorem lattice_point_backward (d b : Nat) (vs : List JointPoint) {q h : Int}
    (hit : pointScore vs q h) :
    ∃ r x,r∈fieldValues (latticeResidues d vs) ∧ h=latticeField d r x ∧
      pointScore (latticePackedVectors d b vs) (latticePack b q r) x := by
  induction vs generalizing q h with
  | nil =>
    have eq : q=0 ∧ h=0 := by simpa [pointScore,jointPoints,Prod.mk.injEq] using hit
    rcases eq with ⟨rfl,rfl⟩
    exact ⟨0,0,by simp [latticeResidues,fieldValues],by simp [latticeField],by simp [latticePackedVectors,pointScore,jointPoints,latticePack]⟩
  | cons v vs ih =>
    let r0 := v.2%(d:Int)
    let u0 := v.2/(d:Int)
    let k0 := latticePack b v.1 r0
    have split : latticeField d r0 u0=v.2 := lattice_split_value d v.2
    rcases (point_score_cons v vs q h).mp hit with old | old | old
    · obtain ⟨r,x,residue,eq,actual⟩ := ih old
      refine ⟨r,x,(extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inl rfl⟩,eq,?_⟩
      exact (point_score_cons (k0,u0) _ _ _).mpr (Or.inl actual)
    · obtain ⟨r,x,residue,eq,actual⟩ := ih old
      refine ⟨r+r0,x+u0,(extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inr (Or.inl rfl)⟩,?_,?_⟩
      · rw [lattice_field_plus,split,← eq]
        ring
      · change pointScore ((k0,u0)::latticePackedVectors d b vs) _ _
        apply (point_score_cons (k0,u0) _ _ _).mpr
        right; left
        change pointScore _ (latticePack b q (r+r0)-k0) (x+u0-u0)
        have key : latticePack b q (r+r0)-k0=latticePack b (q-v.1) r := by
          unfold k0 latticePack
          ring
        rw [key,show x+u0-u0=x by ring]
        exact actual
    · obtain ⟨r,x,residue,eq,actual⟩ := ih old
      refine ⟨r-r0,x-u0,(extend_values_mem r0 _ _).mpr ⟨r,residue,Or.inr (Or.inr rfl)⟩,?_,?_⟩
      · rw [lattice_field_minus,split,← eq]
        ring
      · change pointScore ((k0,u0)::latticePackedVectors d b vs) _ _
        apply (point_score_cons (k0,u0) _ _ _).mpr
        right; right
        change pointScore _ (latticePack b q (r-r0)+k0) (x-u0+u0)
        have key : latticePack b q (r-r0)+k0=latticePack b (q+v.1) r := by
          unfold k0 latticePack
          ring
        rw [key,show x-u0+u0=x by ring]
        exact actual

theorem lattice_decoded_point (d : Nat) (vs : List JointPoint) {k x : Int}
    (hit : pointScore (latticePackedVectors d (latticeRadius d vs) vs) k x) :
    pointScore vs (latticeKeyQuotient (latticeRadius d vs) k)
      (latticeField d (latticeKeyResidue (latticeRadius d vs) k) x) := by
  obtain ⟨q,r,eq,residue,actual⟩ := lattice_point_forward d (latticeRadius d vs) vs hit
  have bound := values_bound _ residue
  have decoded := lattice_pack_decode (latticeRadius d vs) q r bound
  rw [eq,decoded.1,decoded.2]
  exact actual

theorem lattice_encoded_point (d : Nat) (vs : List JointPoint) {q h : Int}
    (hit : pointScore vs q h) :
    ∃ k x,pointScore (latticePackedVectors d (latticeRadius d vs) vs) k x ∧
      latticeKeyQuotient (latticeRadius d vs) k=q ∧
      latticeField d (latticeKeyResidue (latticeRadius d vs) k) x=h := by
  obtain ⟨r,x,residue,eq,actual⟩ := lattice_point_backward d (latticeRadius d vs) vs hit
  have bound := values_bound _ residue
  have decoded := lattice_pack_decode (latticeRadius d vs) q r bound
  refine ⟨latticePack (latticeRadius d vs) q r,x,actual,decoded.1,?_⟩
  rw [decoded.2]
  exact eq.symm

theorem point_score_first_surjective (vs : List JointPoint) {q : Int}
    (hit : q∈fieldValues (vs.map Prod.fst)) : ∃ x,pointScore vs q x := by
  induction vs generalizing q with
  | nil =>
    have eq : q=0 := by simpa [fieldValues] using hit
    exact ⟨0,by simp [eq,pointScore,jointPoints]⟩
  | cons v vs ih =>
    obtain ⟨y,hy,eq⟩ := (extend_values_mem v.1 _ _).mp hit
    obtain ⟨z,hz⟩ := ih hy
    rcases eq with rfl | rfl | rfl
    · exact ⟨z,(point_score_cons v vs _ _).mpr (Or.inl hz)⟩
    · refine ⟨z+v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inl ?_))⟩
      simpa using hz
    · refine ⟨z-v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inr ?_))⟩
      simpa using hz

theorem lattice_packed_width (d b : Nat) (vs : List JointPoint) :
    (fieldValues ((latticePackedVectors d b vs).map Prod.fst)).length≤
      (fieldValues (vs.map Prod.fst)).length*(fieldValues (latticeResidues d vs)).length := by
  let qs := (fieldValues (vs.map Prod.fst)).toFinset
  let rs := (fieldValues (latticeResidues d vs)).toFinset
  let read (p : Int×Int) := latticePack b p.1 p.2
  have sub : (fieldValues ((latticePackedVectors d b vs).map Prod.fst)).toFinset ⊆
      (qs.product rs).image read := by
    intro k hk
    obtain ⟨x,actual⟩ := point_score_first_surjective _ (List.mem_toFinset.mp hk)
    obtain ⟨q,r,eq,residue,original⟩ := lattice_point_forward d b vs actual
    refine Finset.mem_image.mpr ⟨(q,r),Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (point_score_key vs original),List.mem_toFinset.mpr residue⟩,eq.symm⟩
  have count := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [qs,rs,List.toFinset_card_of_nodup (values_nodup _)] using count

#print axioms lattice_pack_decode
#print axioms lattice_decoded_point
#print axioms lattice_encoded_point
#print axioms lattice_packed_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

