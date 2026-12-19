import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureRegion

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

def signValues : List Int → List Int
  | [] => [0]
  | w::ws => ((signValues ws).map (fun x => x+w)++(signValues ws).map (fun x => x-w)).dedup

theorem sign_values_nodup (ws : List Int) : (signValues ws).Nodup := by
  cases ws with
  | nil => simp [signValues]
  | cons w ws => exact List.nodup_dedup _

theorem sign_values_mem (w : Int) (ws : List Int) (z : Int) :
    z ∈ signValues (w::ws) ↔ ∃ x ∈ signValues ws, z=x+w ∨ z=x-w := by
  simp only [signValues,List.mem_dedup,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨x,h,rfl⟩ | ⟨x,h,rfl⟩)
    · exact ⟨x,h,Or.inl rfl⟩
    · exact ⟨x,h,Or.inr rfl⟩
  · rintro ⟨x,h,rfl | rfl⟩
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨x,h,rfl⟩

theorem actual_sign_values (bs : Charges) (s : Nat → Int) (valid : SignSpins s) :
    fieldRows bs s ∈ signValues (bs.map Prod.snd) := by
  induction bs with
  | nil => simp [fieldRows,signValues]
  | cons d bs ih =>
    apply (sign_values_mem d.2 (bs.map Prod.snd) _).mpr
    refine ⟨fieldRows bs s,ih,?_⟩
    change d.2*s d.1+fieldRows bs s=fieldRows bs s+d.2 ∨
      d.2*s d.1+fieldRows bs s=fieldRows bs s-d.2
    rcases valid d.1 with h | h <;> rw [h] <;> simp <;> omega

theorem sign_values_realized (bs : Charges) (distinct : (bs.map Prod.fst).Nodup) {z : Int}
    (mem : z ∈ signValues (bs.map Prod.snd)) :
    ∃ s : Nat → Int, SignSpins s ∧ fieldRows bs s=z := by
  induction bs generalizing z with
  | nil =>
    have e : z=0 := by simpa [signValues] using mem
    exact ⟨fun _ => 1,by intro _; simp,by simp [fieldRows,e]⟩
  | cons d bs ih =>
    have nd := List.nodup_cons.mp distinct
    obtain ⟨x,hx,eq⟩ := (sign_values_mem d.2 (bs.map Prod.snd) z).mp mem
    obtain ⟨s,valid,paid⟩ := ih nd.2 hx
    have preserves (v : Int) : fieldRows bs (updateSpin s d.1 v)=x := by
      rw [field_agrees bs (zero_head_update nd.1 s v),paid]
    have read (v : Int) : fieldRows (d::bs) (updateSpin s d.1 v)=d.2*v+x := by
      change d.2*updateSpin s d.1 v d.1+fieldRows bs (updateSpin s d.1 v)=_
      rw [preserves]
      simp [updateSpin]
    have validUpdate (v : Int) (value : v= -1 ∨ v=1) : SignSpins (updateSpin s d.1 v) := by
      intro i
      by_cases h : i=d.1
      · simpa [updateSpin,h] using value
      · simpa [updateSpin,h] using valid i
    rcases eq with rfl | rfl
    · exact ⟨updateSpin s d.1 1,validUpdate 1 (by simp),by rw [read]; ring⟩
    · exact ⟨updateSpin s d.1 (-1),validUpdate (-1) (by simp),by rw [read]; ring⟩

theorem sign_width_bound {rs : Ramps} {bs : Charges} (positive : 0 < slope rs)
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs) :
    (signValues (bs.map Prod.snd)).length ≤ 2*(rs.length+1) := by
  let carrier := (signValues (bs.map Prod.snd)).toFinset
  let regions := (Finset.univ : Finset Bool).product (Finset.range (rs.length+1))
  have into : ∀ x ∈ carrier, signedRegion rs x ∈ regions := by
    intro x _
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by
      change segmentIndex rs x.natAbs < rs.length+1
      have h := segment_index_bound rs x.natAbs
      omega)⟩
  have inj : Set.InjOn (signedRegion rs) (carrier : Set Int) := by
    intro x hx y hy eq
    obtain ⟨s,hs,readS⟩ := sign_values_realized bs unique (List.mem_toFinset.mp hx)
    obtain ⟨t,ht,readT⟩ := sign_values_realized bs unique (List.mem_toFinset.mp hy)
    rw [← readS,← readT] at eq ⊢
    exact sign_fields_separate positive fit hs ht eq
  have count := Finset.card_le_card_of_injOn (signedRegion rs) into inj
  simpa [carrier,regions,List.toFinset_card_of_nodup (sign_values_nodup _)] using count

theorem ternary_width_from_signs (bs : Charges) (unique : (bs.map Prod.fst).Nodup) :
    (fieldValues (bs.map Prod.snd)).length ≤ (signValues (bs.map Prod.snd)).length^2 := by
  let signs := (signValues (bs.map Prod.snd)).toFinset
  let pairs := signs.product signs
  let avg := fun p : Int × Int => (p.1+p.2)/2
  have sub : (fieldValues (bs.map Prod.snd)).toFinset ⊆ pairs.image avg := by
    intro z hz
    obtain ⟨s,valid,read⟩ := values_realized bs unique (List.mem_toFinset.mp hz)
    let a : Nat → Int := fun i => if s i=0 then 1 else s i
    let b : Nat → Int := fun i => if s i=0 then -1 else s i
    have va : SignSpins a := by
      intro i
      rcases valid i with h | h | h <;> simp [a,h]
    have vb : SignSpins b := by
      intro i
      rcases valid i with h | h | h <;> simp [b,h]
    have eq : (fun i => a i+b i)=(fun i => 2*s i) := by
      funext i
      rcases valid i with h | h | h <;> simp [a,b,h]
    have twice : fieldRows bs (fun i => 2*s i)=2*fieldRows bs s := by
      simpa only [← two_mul] using field_add_spin bs s s
    have total := field_add_spin bs a b
    rw [eq,twice,read] at total
    refine Finset.mem_image.mpr ⟨(fieldRows bs a,fieldRows bs b),Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (actual_sign_values bs a va),List.mem_toFinset.mpr (actual_sign_values bs b vb)⟩,?_⟩
    unfold avg
    omega
  have count := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [pairs,signs,List.toFinset_card_of_nodup (values_nodup _),
    List.toFinset_card_of_nodup (sign_values_nodup _),pow_two] using count

theorem strict_curvature_width {rs : Ramps} {bs : Charges} (positive : 0 < slope rs)
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs) :
    (fieldValues (bs.map Prod.snd)).length ≤ (2*(rs.length+1))^2 :=
  (ternary_width_from_signs bs unique).trans (Nat.pow_le_pow_left (sign_width_bound positive unique fit) 2)

#print axioms sign_width_bound
#print axioms strict_curvature_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

