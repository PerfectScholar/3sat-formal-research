import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetCenteredHull
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadLineCoverExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open scoped BigOperators
set_option maxHeartbeats 3500000

def jointSupport (vs : List JointPoint) : Finset JointPoint := (jointPoints vs).toFinset

@[simp] theorem mem_joint_support {vs : List JointPoint} {p : JointPoint} :
    p∈jointSupport vs ↔ p∈jointPoints vs := List.mem_toFinset

@[simp] theorem joint_support_nil : jointSupport []={(0,0)} := rfl

theorem joint_support_cons (v : JointPoint) (vs : List JointPoint) :
    jointSupport (v::vs)=jointSupport vs ∪ (jointSupport vs).image (jointAdd v) ∪
      (jointSupport vs).image (jointAdd (jointNeg v)) := by
  ext p
  simp [jointSupport,jointPoints]

theorem joint_add_assoc (a b c : JointPoint) : jointAdd (jointAdd a b) c=jointAdd a (jointAdd b c) := by
  apply Prod.ext <;> simp [jointAdd,add_assoc]

theorem joint_support_append (left right : List JointPoint) (p : JointPoint) :
    p∈jointSupport (left++right) ↔
      ∃ a∈jointSupport left,∃ b∈jointSupport right,p=jointAdd a b := by
  induction left generalizing p with
  | nil =>
    simp only [List.nil_append,joint_support_nil,Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨(0,0),rfl,p,h,by simp [jointAdd]⟩
    · rintro ⟨a,rfl,b,h,rfl⟩
      simpa [jointAdd] using h
  | cons v left ih =>
    rw [List.cons_append,joint_support_cons,joint_support_cons]
    simp only [Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ((h | ⟨x,h,rfl⟩) | ⟨x,h,rfl⟩)
      · obtain ⟨a,ha,b,hb,rfl⟩ := (ih p).mp h
        exact ⟨a,Or.inl (Or.inl ha),b,hb,rfl⟩
      · obtain ⟨a,ha,b,hb,rfl⟩ := (ih x).mp h
        exact ⟨jointAdd v a,Or.inl (Or.inr ⟨a,ha,rfl⟩),b,hb,(joint_add_assoc v a b).symm⟩
      · obtain ⟨a,ha,b,hb,rfl⟩ := (ih x).mp h
        exact ⟨jointAdd (jointNeg v) a,Or.inr ⟨a,ha,rfl⟩,b,hb,(joint_add_assoc _ _ _).symm⟩
    · rintro ⟨a,(ha | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩,b,hb,rfl⟩
      · exact Or.inl (Or.inl ((ih _).mpr ⟨a,ha,b,hb,rfl⟩))
      · exact Or.inl (Or.inr ⟨jointAdd x b,(ih _).mpr ⟨x,hx,b,hb,rfl⟩,(joint_add_assoc _ _ _).symm⟩)
      · exact Or.inr ⟨jointAdd x b,(ih _).mpr ⟨x,hx,b,hb,rfl⟩,(joint_add_assoc _ _ _).symm⟩

theorem zero_joint_support (vs : List JointPoint) : (0,0)∈jointSupport vs := by
  induction vs with
  | nil => simp
  | cons v vs ih => rw [joint_support_cons]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ih)

theorem joint_support_growth (v : JointPoint) (vs : List JointPoint) :
    (jointSupport (v::vs)).card≤3*(jointSupport vs).card := by
  rw [joint_support_cons]
  have a := Finset.card_union_le (jointSupport vs) ((jointSupport vs).image (jointAdd v))
  have b := Finset.card_union_le (jointSupport vs ∪ (jointSupport vs).image (jointAdd v))
    ((jointSupport vs).image (jointAdd (jointNeg v)))
  have c := Finset.card_image_le (s:=jointSupport vs) (f:=jointAdd v)
  have d := Finset.card_image_le (s:=jointSupport vs) (f:=jointAdd (jointNeg v))
  omega

theorem joint_support_first_large (vs : List JointPoint) (cap : Nat) (pos : 0<cap)
    (large : cap<(jointSupport vs).card) :
    ∃ left right,vs=left++right ∧ cap<(jointSupport right).card ∧ (jointSupport right).card≤3*cap := by
  induction vs with
  | nil => simp at large; omega
  | cons v vs ih =>
    by_cases h : cap<(jointSupport vs).card
    · obtain ⟨left,right,eq,low,high⟩ := ih h
      exact ⟨v::left,right,by simp [eq],low,high⟩
    · have grow := joint_support_growth v vs
      exact ⟨[],v::vs,rfl,large,by omega⟩

def OnAffineLine (l : AffineValue) (p : JointPoint) : Prop := p.2=affineAt l p.1

instance onAffineLineDecidable (l : AffineValue) (p : JointPoint) : Decidable (OnAffineLine l p) :=
  inferInstanceAs (Decidable (p.2=affineAt l p.1))

def AffineLineCover (ls : List AffineValue) (vs : List JointPoint) : Prop :=
  ∀ p∈jointSupport vs,∃ l∈ls,OnAffineLine l p

theorem affine_lines_unique_intersection {l m : AffineValue} {p q : JointPoint}
    (neq : l≠m) (lp : OnAffineLine l p) (lq : OnAffineLine l q)
    (mp : OnAffineLine m p) (mq : OnAffineLine m q) : p=q := by
  unfold OnAffineLine affineAt at *
  by_cases slope : l.1=m.1
  · have intercept : l.2=m.2 := by rw [slope] at lp; omega
    exact False.elim (neq (Prod.ext slope intercept))
  · have cross : (l.1-m.1)*(p.1-q.1)=0 := by linear_combination -lp+lq+mp-mq
    have x : p.1=q.1 := by
      have h := (mul_eq_zero.mp cross).resolve_left (sub_ne_zero.mpr slope)
      omega
    have y : p.2=q.2 := by rw [x] at lp; omega
    exact Prod.ext x y

theorem affine_cover_rich_line {ls : List AffineValue} {ps : Finset JointPoint} {l : AffineValue}
    (along : ∀ p∈ps,OnAffineLine l p)
    (cover : ∀ p∈ps,∃ m∈ls,OnAffineLine m p)
    (rich : ls.length<ps.card) : l∈ls := by
  classical
  by_contra absent
  let code (p : JointPoint) : AffineValue :=
    if h : p∈ps then Classical.choose (cover p h) else (0,0)
  have spec (p : JointPoint) (hp : p∈ps) : code p∈ls ∧ OnAffineLine (code p) p := by
    unfold code
    rw [dite_eq_left hp]
    exact Classical.choose_spec (cover p hp)
  have into : ∀ p∈ps,code p∈ls.toFinset := fun p hp=>List.mem_toFinset.mpr (spec p hp).1
  have inj : Set.InjOn code (ps:Set JointPoint) := by
    intro p hp q hq same
    have a := spec p hp
    have b := spec q hq
    rw [← same] at b
    have ne : l≠code p := by
      intro e
      exact absent (e ▸ a.1)
    exact affine_lines_unique_intersection ne (along p hp) (along q hq) a.2 b.2
  have bound := (Finset.card_le_card_of_injOn code into inj).trans (List.toFinset_card_le ls)
  omega

theorem affine_cover_rich_support {ls : List AffineValue} {vs : List JointPoint}
    (cover : AffineLineCover ls vs) (large : ls.length^2<(jointSupport vs).card) :
    ∃ l∈ls,ls.length<((jointSupport vs).filter (OnAffineLine l)).card := by
  classical
  by_contra neg
  push Not at neg
  let piece (l : AffineValue) := (jointSupport vs).filter (OnAffineLine l)
  have sub : jointSupport vs ⊆ ls.toFinset.biUnion piece := by
    intro p hp
    obtain ⟨l,hl,hp'⟩ := cover p hp
    exact Finset.mem_biUnion.mpr ⟨l,List.mem_toFinset.mpr hl,Finset.mem_filter.mpr ⟨hp,hp'⟩⟩
  have each (l : AffineValue) (hl : l∈ls.toFinset) : (piece l).card≤ls.length := neg l (List.mem_toFinset.mp hl)
  have count := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ each)
  have bound := Nat.mul_le_mul_right ls.length (List.toFinset_card_le ls)
  rw [pow_two] at large
  omega

def parallelValue (a : Int) (p : JointPoint) : Int := p.2-a*p.1

def parallelVectors (a : Int) (vs : List JointPoint) : List JointPoint :=
  vs.map fun p=>(parallelValue a p,p.1)

def parallelWidth (a : Int) (vs : List JointPoint) : Nat :=
  (fieldValues ((parallelVectors a vs).map Prod.fst)).length

theorem parallel_value_add (a : Int) (p q : JointPoint) :
    parallelValue a (jointAdd p q)=parallelValue a p+parallelValue a q := by
  unfold parallelValue jointAdd
  ring

theorem parallel_value_neg (a : Int) (p : JointPoint) :
    parallelValue a (jointNeg p)= -parallelValue a p := by
  unfold parallelValue jointNeg
  ring

theorem parallel_field_mem (a : Int) (vs : List JointPoint) (z : Int) :
    z∈fieldValues ((parallelVectors a vs).map Prod.fst) ↔
      z∈(jointSupport vs).image (parallelValue a) := by
  induction vs generalizing z with
  | nil => simp [parallelVectors,parallelValue,fieldValues]
  | cons v vs ih =>
    change z∈extendValues (parallelValue a v) (fieldValues ((parallelVectors a vs).map Prod.fst)) ↔ _
    rw [extend_values_mem,joint_support_cons]
    simp only [Finset.mem_image,Finset.mem_union]
    constructor
    · rintro ⟨x,h,e⟩
      obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ((ih x).mp h)
      rcases e with e | e | e
      · exact ⟨p,Or.inl (Or.inl hp),eq.trans e.symm⟩
      · exact ⟨jointAdd v p,Or.inl (Or.inr ⟨p,hp,rfl⟩),by rw [parallel_value_add,eq,e]; ring⟩
      · exact ⟨jointAdd (jointNeg v) p,Or.inr ⟨p,hp,rfl⟩,by rw [parallel_value_add,parallel_value_neg,eq,e]; ring⟩
    · rintro ⟨p,(hp | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩,rfl⟩
      · exact ⟨parallelValue a p,(ih _).mpr (Finset.mem_image.mpr ⟨p,hp,rfl⟩),Or.inl rfl⟩
      · exact ⟨parallelValue a x,(ih _).mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
          Or.inr (Or.inl (by rw [parallel_value_add,add_comm]))⟩
      · exact ⟨parallelValue a x,(ih _).mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
          Or.inr (Or.inr (by rw [parallel_value_add,parallel_value_neg]; ring))⟩

theorem parallel_width_card (a : Int) (vs : List JointPoint) :
    parallelWidth a vs=((jointSupport vs).image (parallelValue a)).card := by
  unfold parallelWidth
  rw [← List.toFinset_card_of_nodup (values_nodup _)]
  congr 1
  ext z
  simp only [List.mem_toFinset]
  exact parallel_field_mem a vs z

def translatedAffine (l : AffineValue) (p : JointPoint) : AffineValue :=
  (l.1,l.2+parallelValue l.1 p)

theorem translated_affine_contains {l : AffineValue} {q : JointPoint} (p : JointPoint)
    (h : OnAffineLine l q) : OnAffineLine (translatedAffine l p) (jointAdd p q) := by
  unfold OnAffineLine affineAt at h ⊢
  unfold translatedAffine parallelValue jointAdd
  linear_combination h

theorem translated_rich_line_member {ls : List AffineValue} {left right : List JointPoint}
    (cover : AffineLineCover ls (left++right)) (l : AffineValue)
    (rich : ls.length<((jointSupport right).filter (OnAffineLine l)).card)
    {p : JointPoint} (hp : p∈jointSupport left) : translatedAffine l p∈ls := by
  let ps := ((jointSupport right).filter (OnAffineLine l)).image (jointAdd p)
  have injective : Function.Injective (jointAdd p) := by
    intro a b h
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    simp only [jointAdd] at x y
    exact Prod.ext (by omega) (by omega)
  have count : ls.length<ps.card := by
    unfold ps
    rwa [Finset.card_image_of_injective _ injective]
  apply affine_cover_rich_line (ps:=ps) _ _ count
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact translated_affine_contains p (Finset.mem_filter.mp hx).2
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact cover _ ((joint_support_append left right _).mpr ⟨p,hp,x,(Finset.mem_filter.mp hx).1,rfl⟩)

theorem affine_cover_parallel_width {ls : List AffineValue} {vs : List JointPoint}
    (cover : AffineLineCover ls vs) :
    ∃ l∈ls, parallelWidth l.1 vs≤3*ls.length^3 := by
  classical
  obtain ⟨l0,l0mem,_⟩ := cover (0,0) (zero_joint_support vs)
  have pos : 0<ls.length := List.length_pos_of_mem l0mem
  by_cases small : (jointSupport vs).card≤ls.length^2
  · refine ⟨l0,l0mem,?_⟩
    rw [parallel_width_card]
    have bound := (Finset.card_image_le (s:=jointSupport vs) (f:=parallelValue l0.1)).trans small
    nlinarith only [bound,pow_succ ls.length 2,show 1≤ls.length by omega]
  · obtain ⟨left,right,eq,low,high⟩ := joint_support_first_large vs (ls.length^2) (by positivity) (by omega)
    rw [eq] at cover
    have rightCover : AffineLineCover ls right := by
      intro p hp
      apply cover p
      apply (joint_support_append left right p).mpr
      exact ⟨(0,0),zero_joint_support left,p,hp,by simp [jointAdd]⟩
    obtain ⟨l,lmem,rich⟩ := affine_cover_rich_support rightCover low
    refine ⟨l,lmem,?_⟩
    let choices := ls.toFinset.product (jointSupport right)
    let read (p : AffineValue×JointPoint) := p.1.2-l.2+parallelValue l.1 p.2
    have sub : (jointSupport vs).image (parallelValue l.1) ⊆ choices.image read := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      rw [eq] at hp
      obtain ⟨a,ha,b,hb,rfl⟩ := (joint_support_append left right p).mp hp
      have h := translated_rich_line_member cover l rich ha
      refine Finset.mem_image.mpr ⟨(translatedAffine l a,b),Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr h,hb⟩,?_⟩
      unfold read translatedAffine
      rw [parallel_value_add]
      ring
    have bound := (Finset.card_le_card sub).trans (Finset.card_image_le (s:=choices) (f:=read))
    rw [parallel_width_card]
    have choicesBound : choices.card≤ls.length*(3*ls.length^2) := by
      change (ls.toFinset ×ˢ jointSupport right).card≤_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (List.toFinset_card_le ls) high
    exact bound.trans (choicesBound.trans (by ring_nf; simp))

#print axioms joint_support_append
#print axioms affine_cover_rich_line
#print axioms translated_rich_line_member
#print axioms affine_cover_parallel_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


