import ResidualSignedTwoSlackProfiles

/-! One opposite representative per row suffices to span all feasible two-row slacks. -/
namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib Cslib.LinearAlgebra Matrix
open scoped BigOperators Matrix
open SingleSlack (Indices leftBasis)

set_option maxHeartbeats 4600000

def partner (ps : List Profile) (i : Nat) : Option (Profile × Nat) :=
  ps.zipIdx.find? (fun e => compat (ps.getD i (0,[])) e.1)

def generator (ps : List Profile) (i : Nat) : List ℚ :=
  let a := ps.getD i (0,[])
  if a.1 == 0 then (List.range ps.length).map (fun k => if k == i then 1 else 0)
  else match partner ps i with
    | none => List.replicate ps.length 0
    | some (b,j) => (List.range ps.length).map (fun k =>
        (if k == i then |a.1|⁻¹ else 0) + (if k == j then |b.1|⁻¹ else 0))

def generators (p : Problem) : List (List ℚ) :=
  let ps := profiles p
  (List.range ps.length).map (generator ps)

theorem generators_length (p : Problem) : (generators p).length = p.1.length := by
  simp [generators,profiles_length]

def genVec (p : Problem) (i : Indices p) : Indices p → ℚ :=
  fun j => ((generators p).getD i.val []).getD j.val 0

private theorem genVec_entry (p : Problem) (i j : Indices p) :
    genVec p i j = (generator (profiles p) i.val).getD j.val 0 := by
  have hi : i.val < (generators p).length := by simpa only [generators_length] using i.isLt
  have row : (generators p).getD i.val [] = generator (profiles p) i.val := by
    rw [List.getD_eq_getElem _ _ hi]
    simp only [generators,List.getElem_map,List.getElem_range]
  rw [genVec,row]

private theorem mem_partner (p : Problem) (j : Indices p) :
    (read p j,j.val) ∈ (profiles p).zipIdx := by
  apply List.mem_zipIdx_iff_getElem?.mpr
  have h : j.val < (profiles p).length := by simpa only [profiles_length] using j.isLt
  rw [List.getElem?_eq_getElem h,← List.getD_eq_getElem _ (0,[]) h,profiles_at]

private theorem partner_sound {p : Problem} {i : Indices p} {b : Profile} {k : Nat}
    (h : partner (profiles p) i.val = some (b,k)) :
    ∃ j : Indices p, j.val = k ∧ read p j = b ∧ differentSide (read p i) (read p j) := by
  obtain ⟨hk,hb⟩ := List.getElem?_eq_some_iff.mp
    (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h))
  let j : Indices p := ⟨k,by simpa only [profiles_length] using hk⟩
  have row : read p j = b := (profiles_at p j).symm.trans ((List.getD_eq_getElem _ _ hk).trans hb)
  have found := List.find?_some h
  change compat ((profiles p).getD i.val (0,[])) b = true at found
  rw [profiles_at,← row,compat_exact] at found
  exact ⟨j,rfl,row,found⟩

private theorem partner_exists {p : Problem} {i j : Indices p}
    (h : differentSide (read p i) (read p j)) :
    ∃ k : Indices p, partner (profiles p) i.val = some (read p k,k.val) ∧
      differentSide (read p i) (read p k) := by
  cases eq : partner (profiles p) i.val with
  | none =>
    have no := List.find?_eq_none.mp eq _ (mem_partner p j)
    change ¬compat ((profiles p).getD i.val (0,[])) (read p j) = true at no
    rw [profiles_at,(compat_exact ..).mpr h] at no
    contradiction
  | some pair =>
    obtain ⟨b,n⟩ := pair
    obtain ⟨k,hk,hr,side⟩ := partner_sound eq
    exact ⟨k,by rw [hr,hk],side⟩

private theorem partner_same_key {p : Problem} {i j : Indices p}
    (h : key (read p i) = key (read p j)) (hi : (read p i).1 ≠ 0) (hj : (read p j).1 ≠ 0) :
    partner (profiles p) i.val = partner (profiles p) j.val := by
  unfold partner
  rw [profiles_at,profiles_at]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [compat_exact,compat_exact]
  exact ⟨differentSide_sameKey h hj,differentSide_sameKey h.symm hi⟩

private theorem genVec_free {p : Problem} {i : Indices p} (h : (read p i).1 = 0) :
    genVec p i = Pi.single i 1 := by
  funext j
  rw [genVec_entry]
  simp only [generator,profiles_at,h,beq_self_eq_true,ite_true]
  have hj : j.val < (List.range (profiles p).length |>.map
      (fun k => if k == i.val then (1 : ℚ) else 0)).length := by
    simpa only [List.length_map,List.length_range,profiles_length] using j.isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_map,List.getElem_range]
  by_cases eq : j = i
  · subst j
    simp
  · have diff : j.val ≠ i.val := fun h => eq (Fin.ext h)
    rw [Pi.single_eq_of_ne eq]
    simp [diff]

private theorem genVec_none {p : Problem} {i : Indices p} (h : (read p i).1 ≠ 0)
    (eq : partner (profiles p) i.val = none) : genVec p i = 0 := by
  funext j
  rw [genVec_entry]
  simp only [generator,profiles_at,beq_iff_eq,h,ite_false,eq,Pi.zero_apply]
  have hj : j.val < (List.replicate (profiles p).length (0 : ℚ)).length := by
    simpa only [List.length_replicate,profiles_length] using j.isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_replicate]

private theorem genVec_some {p : Problem} {i j : Indices p} (h : (read p i).1 ≠ 0)
    (eq : partner (profiles p) i.val = some (read p j,j.val)) : genVec p i = signedPair p i j := by
  funext k
  rw [genVec_entry]
  simp only [generator,profiles_at,beq_iff_eq,h,ite_false,eq]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range,profiles_length] using k.isLt),
    List.getElem_map,List.getElem_range]
  have unit (l : Indices p) (t : ℚ) :
      (if k.val = l.val then t else 0) = (Pi.single l t : Indices p → ℚ) k := by
    by_cases same : k = l
    · subst k
      simp
    · have diff : k.val ≠ l.val := fun h => same (Fin.ext h)
      rw [Pi.single_eq_of_ne same,ite_eq_right diff]
  simp only [signedPair,Pi.add_apply,unit]

def Small (p : Problem) (b : Indices p → ℚ) : Prop :=
  b = 0 ∨ (∃ i t, 0 < t ∧ b = Pi.single i t) ∨
    ∃ i j t u, i ≠ j ∧ 0 < t ∧ 0 < u ∧ b = Pi.single i t + Pi.single j u

def Admissible (p : Problem) (x : Vec p) : Prop := Small p ((table p).toMatrix *ᵥ x)

def genSpan (p : Problem) : Submodule ℚ (Indices p → ℚ) := Submodule.span ℚ (Set.range (genVec p))

theorem genVec_feasible (p : Problem) (i : Indices p) :
    Small p (genVec p i) ∧ ∃ x : Vec p, (table p).toMatrix *ᵥ x = genVec p i := by
  by_cases hz : (read p i).1 = 0
  · rw [genVec_free hz]
    exact ⟨Or.inr (Or.inl ⟨i,1,one_pos,rfl⟩),(zero_profile_iff p i).mp hz⟩
  cases h : partner (profiles p) i.val with
  | none =>
    rw [genVec_none hz h]
    exact ⟨Or.inl rfl,⟨0,Matrix.mulVec_zero _⟩⟩
  | some e =>
    obtain ⟨b,k⟩ := e
    obtain ⟨j,hj,hr,side⟩ := partner_sound h
    rw [genVec_some hz (by rw [hr,hj]; exact h)]
    have apart : i ≠ j := fun eq => differentSide_not_self _ (eq ▸ side)
    exact ⟨Or.inr (Or.inr ⟨i,j,_,_,apart,inv_pos.mpr (abs_pos.mpr side.1),
      inv_pos.mpr (abs_pos.mpr side.2.1),rfl⟩),pair_in_image side⟩

private theorem pair_mem {p : Problem} {i j : Indices p}
    (h : differentSide (read p i) (read p j)) : signedPair p i j ∈ genSpan p := by
  obtain ⟨n,hn,hsn⟩ := partner_exists h
  obtain ⟨k,hk,_⟩ := partner_exists (differentSide_symm h)
  have neighbor : partner (profiles p) n.val = some (read p k,k.val) :=
    (partner_same_key (differentSide_key hsn h) hsn.2.1 h.2.1).trans hk
  have gen_mem (i : Indices p) : genVec p i ∈ genSpan p :=
    Submodule.subset_span (Set.mem_range_self i)
  have combined := (genSpan p).sub_mem ((genSpan p).add_mem (gen_mem i) (gen_mem j)) (gen_mem n)
  rw [genVec_some h.1 hn,genVec_some h.2.1 hk,genVec_some hsn.2.1 neighbor] at combined
  convert combined using 1
  unfold signedPair
  abel

private theorem unit_mem {p : Problem} {i : Indices p} (h : (read p i).1 = 0) (t : ℚ) :
    Pi.single i t ∈ genSpan p := by
  have m : genVec p i ∈ genSpan p := Submodule.subset_span (Set.mem_range_self i)
  have sm := (genSpan p).smul_mem t m
  rwa [genVec_free h,← Pi.single_smul,smul_eq_mul,mul_one] at sm

theorem admissible_span {p : Problem} {x : Vec p} (h : Admissible p x) :
    (table p).toMatrix *ᵥ x ∈ genSpan p := by
  rcases h with hz | ⟨i,t,ht,eq⟩ | ⟨i,j,t,u,_,ht,hu,eq⟩
  · rw [hz]
    exact (genSpan p).zero_mem
  · rw [eq]
    apply unit_mem _ _
    apply (zero_profile_iff_basis p i).mpr
    intro w hw
    have h := (vanishes_iff p _).mp ⟨x,eq⟩ w hw
    change Pi.single i t ⬝ᵥ (fun l => w.getD l.val 0) = 0 at h
    rw [single_dotProduct] at h
    exact (mul_eq_zero.mp h).resolve_left ht.ne'
  · rw [eq]
    have piv := pair_pivots ht hu ⟨x,eq⟩
    by_cases ip : (read p i).1 = 0
    · have jp : (read p j).1 = 0 := by simp [piv,ip]
      exact (genSpan p).add_mem (unit_mem ip t) (unit_mem jp u)
    · have side := pair_forces_opposite ht hu ip ⟨x,eq⟩
      have ap : 0 < |(read p i).1| := abs_pos.mpr ip
      have bp : 0 < |(read p j).1| := abs_pos.mpr side.2.1
      have rel : u * |(read p j).1| = t * |(read p i).1| := by
        rw [piv,abs_mul,abs_neg,abs_of_pos (div_pos ht hu)]
        field_simp [hu.ne']
      have sm := (genSpan p).smul_mem (t * |(read p i).1|) (pair_mem side)
      rwa [signedPair,smul_add,← Pi.single_smul,← Pi.single_smul,smul_eq_mul,smul_eq_mul,
        mul_assoc,mul_inv_cancel₀ ap.ne',mul_one,← rel,mul_assoc,mul_inv_cancel₀ bp.ne',mul_one] at sm

#print axioms genVec_feasible
#print axioms admissible_span

end CanonicalResidual.SignedKernelAutarky.TwoSlack
