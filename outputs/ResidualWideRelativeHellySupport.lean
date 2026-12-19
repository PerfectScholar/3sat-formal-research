import ResidualWideRelativePairCompatibility

/-! Recognize when pairwise overlap of support sets preserves common support. -/
namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly

def twoOf (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

def twoOfSupport (test : α → β → Bool) (x y z : α) (f : β) : Bool :=
  twoOf (test x f) (test y f) (test z f)

def scan (ground : List α) (family : List β) (test : α → β → Bool) : Bool :=
  ground.all fun x => ground.all fun y => ground.all fun z =>
    ground.any fun w => family.all fun f => !(twoOfSupport test x y z f) || test w f

def Common (ground : List α) (test : α → β → Bool) (picked : List β) : Prop :=
  ∃ w ∈ ground,∀ f ∈ picked,test w f = true

def PairwiseSupport (ground : List α) (test : α → β → Bool) (picked : List β) : Prop :=
  ∀ f ∈ picked,∀ g ∈ picked,Common ground test [f,g]

def HasTwoHelly (ground : List α) (family : List β) (test : α → β → Bool) : Prop :=
  ∀ picked : List β,(∀ f ∈ picked,f ∈ family) → PairwiseSupport ground test picked →
    Common ground test picked

private theorem two_of_support_exact (test : α → β → Bool) (x y z : α) (f : β) :
    twoOfSupport test x y z f = true ↔
      (test x f = true ∧ test y f = true) ∨ (test x f = true ∧ test z f = true) ∨
        (test y f = true ∧ test z f = true) := by
  simp only [twoOfSupport,twoOf,Bool.or_eq_true,Bool.and_eq_true,or_assoc]

theorem scan_exact (ground : List α) (family : List β) (test : α → β → Bool) :
    scan ground family test = true ↔ ∀ x ∈ ground,∀ y ∈ ground,∀ z ∈ ground,
      Common ground test (family.filter (twoOfSupport test x y z)) := by
  simp only [scan,Common,List.all_eq_true,List.any_eq_true,List.mem_filter]
  constructor
  · intro checked x hx y hy z hz
    obtain ⟨w,hw,covers⟩ := checked x hx y hy z hz
    exact ⟨w,hw,fun f hf => by simpa [hf.2] using covers f hf.1⟩
  · intro checked x hx y hy z hz
    obtain ⟨w,hw,covers⟩ := checked x hx y hy z hz
    refine ⟨w,hw,fun f hf => ?_⟩
    cases h : twoOfSupport test x y z f
    · simp
    · simpa [h] using covers f ⟨hf,h⟩

theorem common_of_scan {ground : List α} {family : List β} {test : α → β → Bool}
    (nonempty : ground ≠ []) (pass : scan ground family test = true) :
    HasTwoHelly ground family test := by
  have check := (scan_exact ground family test).mp pass
  have enough (fuel : Nat) (picked : List β) (bound : picked.length ≤ fuel)
      (sub : ∀ f ∈ picked,f ∈ family) (pairs : PairwiseSupport ground test picked) :
      Common ground test picked := by
    induction fuel generalizing picked with
    | zero =>
      have nil : picked = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨w,hw,by simp [nil]⟩
    | succ fuel ih =>
      rcases picked with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
        exact ⟨w,hw,by simp⟩
      · obtain ⟨w,hw,cover⟩ := pairs a (by simp) a (by simp)
        exact ⟨w,hw,fun f hf => cover f (List.mem_cons_of_mem _ hf)⟩
      · exact pairs a (by simp) b (by simp)
      · have smaller (sublist : List β) (width : sublist.length ≤ fuel)
            (fromInput : ∀ f ∈ sublist,f ∈ a :: b :: c :: rest) :
            Common ground test sublist :=
          ih sublist width (fun f hf => sub f (fromInput f hf))
            (fun f hf g hg => pairs f (fromInput f hf) g (fromInput g hg))
        simp only [List.length_cons] at bound
        obtain ⟨x,hx,xc⟩ := smaller (b :: c :: rest) (by simp only [List.length_cons]; omega)
          (fun _ h => List.mem_cons_of_mem _ h)
        obtain ⟨y,hy,yc⟩ := smaller (a :: c :: rest) (by simp only [List.length_cons]; omega)
          (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
        obtain ⟨z,hz,zc⟩ := smaller (a :: b :: rest) (by simp only [List.length_cons]; omega)
          (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
        obtain ⟨w,hw,cover⟩ := check x hx y hy z hz
        refine ⟨w,hw,fun f hf => cover f (List.mem_filter.mpr ⟨sub f hf,?_⟩)⟩
        apply (two_of_support_exact test x y z f).mpr
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hr
        · exact Or.inr (Or.inr ⟨yc _ (by simp),zc _ (by simp)⟩)
        · exact Or.inr (Or.inl ⟨xc _ (by simp),zc _ (by simp)⟩)
        · exact Or.inl ⟨xc _ (by simp),yc _ (by simp)⟩
        · exact Or.inl ⟨xc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
            yc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩
  exact fun picked sub pairs => enough picked.length picked le_rfl sub pairs

theorem scan_of_common {ground : List α} {family : List β} {test : α → β → Bool}
    (helly : HasTwoHelly ground family test) : scan ground family test = true := by
  apply (scan_exact ground family test).mpr
  intro x hx y hy z hz
  apply helly _ (fun f hf => (List.mem_filter.mp hf).1)
  intro f hf g hg
  have xf := (two_of_support_exact test x y z f).mp (List.mem_filter.mp hf).2
  have xg := (two_of_support_exact test x y z g).mp (List.mem_filter.mp hg).2
  have pair (w : α) (hw : w ∈ ground) (first : test w f = true) (second : test w g = true) :
      Common ground test [f,g] := by
    refine ⟨w,hw,fun k hk => ?_⟩
    rcases List.mem_pair.mp hk with rfl | rfl <;> assumption
  have cx := pair x hx
  have cy := pair y hy
  have cz := pair z hz
  tauto

theorem scan_iff_two_helly {ground : List α} {family : List β} {test : α → β → Bool}
    (nonempty : ground ≠ []) : scan ground family test = true ↔ HasTwoHelly ground family test :=
  ⟨common_of_scan nonempty,scan_of_common⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly
