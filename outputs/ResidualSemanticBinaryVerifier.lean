import ResidualSemanticBinary

/-! Exact binary representability, with or without hidden variables, has a native coNP verifier. -/
namespace CanonicalResidual.SemanticBinary

open BoundaryStates Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

theorem exact_binary_iff (f : CNF Nat) :
    (∃ g : CNF Nat, (∀ c ∈ g, c.length ≤ 2) ∧
      ∀ a, GuardedCoreProjection.Projects g f.vars a ↔ f.eval a = true) ↔
    MajorityClosed (fun a => f.eval a = true) := by
  constructor
  · rintro ⟨g,width,exact_⟩ a b c ha hb hc
    exact (exact_ _).mp (BinaryCoreSummary.projected_majority g f.vars width _ _ _
      ((exact_ a).mpr ha) ((exact_ b).mpr hb) ((exact_ c).mpr hc))
  · intro closed
    have identity (a : Nat → Bool) : GuardedCoreProjection.Projects f f.vars a ↔ f.eval a = true := by
      constructor
      · rintro ⟨w,model,agrees⟩
        exact (CNF.eval_congr (φ := f) agrees).symm.trans model
      · intro model
        exact ⟨a,model,fun _ _ => rfl⟩
    have projected : MajorityClosed (GuardedCoreProjection.Projects f f.vars) := by
      intro a b c ha hb hc
      exact (identity _).mpr (closed a b c ((identity a).mp ha) ((identity b).mp hb) ((identity c).mp hc))
    have checked := (BinaryCoreSummary.exact_iff_majority f f.vars (fun _ h => h)).mpr projected
    have exact_ := (BinaryCoreSummary.exactCheck_iff f f.vars (fun _ h => h)).mp checked
    let g := BinaryCoreSummary.summary (GuardedCoreProjection.modelTable f) f.vars
    refine ⟨g,BinaryCoreSummary.summary_width _ _,fun a => ?_⟩
    have self : GuardedCoreProjection.Projects g f.vars a ↔ g.eval a = true := by
      constructor
      · rintro ⟨w,model,agrees⟩
        exact (CNF.eval_congr (φ := g) fun v hv => agrees v (BinaryCoreSummary.summary_scope _ _ hv)).symm.trans model
      · intro model
        exact ⟨a,model,fun _ _ => rfl⟩
    exact self.trans ((exact_ a).trans (identity a))

private abbrev Certificate := CNF Nat × List Bool
private abbrev encCertificate := encPair encCNF encBits

private def segment (q : Certificate) : Nat → List Bool
  | 0 => q.2
  | i+1 => (segment q i).drop q.1.vars.length

private def assignment (q : Certificate) (i : Nat) (v : Nat) : Bool :=
  SAT.assignment q.1 (segment q i) v

private def widthTest (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

private theorem widthTest_iff (f : CNF Nat) : widthTest f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by
  simp [widthTest,List.all_eq_true]

def ternaryFailureVerifier (mix : Bool → Bool → Bool → Bool) (q : Certificate) : Bool :=
  q.1.eval (assignment q 0) && q.1.eval (assignment q 1) && q.1.eval (assignment q 2) &&
    !q.1.eval (fun v => mix (assignment q 0 v) (assignment q 1 v) (assignment q 2 v))

def majorityFailureVerifier : Certificate → Bool := ternaryFailureVerifier BoundaryStates.majority

def verifier (q : Certificate) : Bool :=
  !widthTest q.1 || !q.1.eval (fun _ => false) || majorityFailureVerifier q

private theorem segment_poly (i : Nat) :
    ComputableInPolyTime (fun q => segment q i) encCertificate encBits := by
  have size : ComputableInPolyTime (fun q : Certificate => q.1.vars.length) encCertificate encUnary := by
    fun_prop
  induction i with
  | zero => exact snd encCNF encBits
  | succ i ih => exact bitsDropWithInput ih size

private theorem assignment_poly (i : Nat) :
    ComputableInPolyTime (fun q : Certificate × Nat => assignment q.1 i q.2)
      (encPair encCertificate encNat) encBool := by
  have row := (fst encCNF encBits).prod (segment_poly i)
  exact SAT.computableInPolyTime_assignment.comp
    ((row.comp (fst encCertificate encNat)).prod (snd encCertificate encNat))

theorem ternary_failure_verifier_poly (mix : Bool → Bool → Bool → Bool)
    (native : ComputableInPolyTime (fun b : Bool × Bool × Bool => mix b.1 b.2.1 b.2.2)
      (encPair encBool (encPair encBool encBool)) encBool) :
    ComputableInPolyTime (ternaryFailureVerifier mix) encCertificate encBool := by
  have input := fst encCNF encBits
  have a := CNF.computableInPolyTime_eval (σ := fun q v => assignment q 0 v) input (assignment_poly 0)
  have b := CNF.computableInPolyTime_eval (σ := fun q v => assignment q 1 v) input (assignment_poly 1)
  have c := CNF.computableInPolyTime_eval (σ := fun q v => assignment q 2 v) input (assignment_poly 2)
  have mixture : ComputableInPolyTime (fun q : Certificate × Nat =>
      mix (assignment q.1 0 q.2) (assignment q.1 1 q.2) (assignment q.1 2 q.2))
      (encPair encCertificate encNat) encBool :=
    native.comp ((assignment_poly 0).prod ((assignment_poly 1).prod (assignment_poly 2)))
  have mixed := CNF.computableInPolyTime_eval (σ := fun q v =>
    mix (assignment q 0 v) (assignment q 1 v) (assignment q 2 v)) input mixture
  unfold ternaryFailureVerifier
  fun_prop

theorem majority_failure_verifier_poly :
    ComputableInPolyTime majorityFailureVerifier encCertificate encBool := by
  refine ternary_failure_verifier_poly BoundaryStates.majority ?_
  unfold BoundaryStates.majority
  fun_prop

theorem verifier_poly : ComputableInPolyTime verifier encCertificate encBool := by
  have input := fst encCNF encBits
  have width : ComputableInPolyTime widthTest encCNF encBool := by unfold widthTest; fun_prop
  have test : ComputableInPolyTime (fun q : Certificate => widthTest q.1) encCertificate encBool :=
    width.comp input
  have zero := CNF.computableInPolyTime_eval (σ := fun _ _ => false) input (const false)
  have failure := majority_failure_verifier_poly
  unfold verifier
  fun_prop

def TernaryClosed (mix : Bool → Bool → Bool → Bool) (f : CNF Nat) : Prop :=
  ∀ a b c,f.eval a = true → f.eval b = true → f.eval c = true →
    f.eval (fun v => mix (a v) (b v) (c v)) = true

private theorem not_closed_iff (mix : Bool → Bool → Bool → Bool) (f : CNF Nat) :
    ¬TernaryClosed mix f ↔ ∃ a b c,f.eval a = true ∧ f.eval b = true ∧ f.eval c = true ∧
        f.eval (fun v => mix (a v) (b v) (c v)) = false := by
  classical
  constructor
  · intro no
    obtain ⟨a,no⟩ := not_forall.mp no
    obtain ⟨b,no⟩ := not_forall.mp no
    obtain ⟨c,no⟩ := not_forall.mp no
    obtain ⟨ha,no⟩ := not_imp.mp no
    obtain ⟨hb,no⟩ := not_imp.mp no
    obtain ⟨hc,no⟩ := not_imp.mp no
    exact ⟨a,b,c,ha,hb,hc,Bool.eq_false_iff.mpr no⟩
  · rintro ⟨a,b,c,ha,hb,hc,fail⟩ closed
    exact Bool.false_ne_true (fail.symm.trans (closed a b c ha hb hc))

private theorem triple_segments (f : CNF Nat) (a b c : Nat → Bool) (pad : List Bool) :
    let q : Certificate := (f, f.vars.map a ++ (f.vars.map b ++ (f.vars.map c ++ pad)))
    ∀ v ∈ f.vars, assignment q 0 v = a v ∧ assignment q 1 v = b v ∧ assignment q 2 v = c v := by
  intro q v live
  have sizeA : (f.vars.map a).length = f.vars.length := by simp
  have sizeB : (f.vars.map b).length = f.vars.length := by simp
  have one : segment q 1 = f.vars.map b ++ (f.vars.map c ++ pad) := by
    change (f.vars.map a ++ _).drop f.vars.length = _
    rw [← sizeA,List.drop_append_length]
  have two : segment q 2 = f.vars.map c ++ pad := by
    change (segment q 1).drop f.vars.length = _
    rw [one,← sizeB,List.drop_append_length]
  refine ⟨SAT.assignment_vars_map_append f a _ live,?_,?_⟩
  · unfold assignment
    rw [one]
    exact SAT.assignment_vars_map_append f b _ live
  · unfold assignment
    rw [two]
    exact SAT.assignment_vars_map_append f c _ live

private theorem ternary_failure_sound {mix : Bool → Bool → Bool → Bool} {f : CNF Nat} {word : List Bool}
    (accepts : ternaryFailureVerifier mix (f,word) = true) : ¬TernaryClosed mix f := by
  have triple : f.eval (assignment (f,word) 0) = true ∧ f.eval (assignment (f,word) 1) = true ∧
      f.eval (assignment (f,word) 2) = true ∧
      f.eval (fun v => mix (assignment (f,word) 0 v)
        (assignment (f,word) 1 v) (assignment (f,word) 2 v)) = false := by
    simpa [ternaryFailureVerifier,and_assoc] using accepts
  exact (not_closed_iff mix f).mpr ⟨_,_,_,triple.1,triple.2.1,triple.2.2.1,triple.2.2.2⟩

private theorem ternary_failure_certificate {mix : Bool → Bool → Bool → Bool} {f : CNF Nat}
    (no : ¬TernaryClosed mix f) :
    ∃ word : List Bool,word.length ≤ 3 * (encCNF f).length ∧
      ∀ pad,ternaryFailureVerifier mix (f,word ++ List.replicate pad false) = true := by
  obtain ⟨a,b,c,ha,hb,hc,bad⟩ := (not_closed_iff mix f).mp no
  refine ⟨f.vars.map a ++ (f.vars.map b ++ f.vars.map c),?_,fun pad => ?_⟩
  · simp only [List.length_append,List.length_map]
    have n := SAT.length_vars_le f
    omega
  · let q : Certificate := (f,f.vars.map a ++ (f.vars.map b ++ (f.vars.map c ++ List.replicate pad false)))
    have agree := triple_segments f a b c (List.replicate pad false)
    have ea : f.eval (assignment q 0) = true :=
      (CNF.eval_congr (φ := f) fun v hv => (agree v hv).1).trans ha
    have eb : f.eval (assignment q 1) = true :=
      (CNF.eval_congr (φ := f) fun v hv => (agree v hv).2.1).trans hb
    have ec : f.eval (assignment q 2) = true :=
      (CNF.eval_congr (φ := f) fun v hv => (agree v hv).2.2).trans hc
    have em : f.eval (fun v => mix (assignment q 0 v) (assignment q 1 v)
        (assignment q 2 v)) = false := by
      apply Eq.trans _ bad
      apply CNF.eval_congr
      intro v hv
      obtain ⟨e₀,e₁,e₂⟩ := agree v hv
      dsimp only [q]
      rw [e₀,e₁,e₂]
    rw [List.append_assoc,List.append_assoc]
    change (f.eval (assignment q 0) && f.eval (assignment q 1) && f.eval (assignment q 2) &&
      !f.eval (fun v => mix (assignment q 0 v) (assignment q 1 v)
        (assignment q 2 v))) = true
    simp [ea,eb,ec,em]

def MajorityLanguage : Set (CNF Nat) := {f | MajorityClosed (fun a => f.eval a = true)}

theorem ternary_failure_verifies (mix : Bool → Bool → Bool → Bool) :
    IsVerifier encCNF (Polynomial.C 3 * Polynomial.X) (ternaryFailureVerifier mix) {f | TernaryClosed mix f}ᶜ := by
  apply IsVerifier.of_padding
  · intro f word _ accepts good
    exact ternary_failure_sound accepts good
  · intro f negative
    obtain ⟨word,length,all⟩ := ternary_failure_certificate (mix := mix) negative
    refine ⟨word,?_,all⟩
    simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using length

theorem ternary_mem_coNP (mix : Bool → Bool → Bool → Bool)
    (native : ComputableInPolyTime (fun b : Bool × Bool × Bool => mix b.1 b.2.1 b.2.2)
      (encPair encBool (encPair encBool encBool)) encBool) : {f | TernaryClosed mix f} ∈ coNP encCNF :=
  mem_coNP.mpr (mem_NP.mpr ⟨_,_,ternary_failure_verifier_poly mix native,ternary_failure_verifies mix⟩)

theorem majority_failure_verifies :
    IsVerifier encCNF (Polynomial.C 3 * Polynomial.X) majorityFailureVerifier MajorityLanguageᶜ :=
  ternary_failure_verifies BoundaryStates.majority

theorem majority_mem_coNP : MajorityLanguage ∈ coNP encCNF :=
  mem_coNP.mpr (mem_NP.mpr ⟨_,_,majority_failure_verifier_poly,majority_failure_verifies⟩)

private theorem verifies_complement :
    IsVerifier encCNF (Polynomial.C 3 * Polynomial.X) verifier KnownModelMajorityᶜ := by
  apply IsVerifier.of_padding
  · intro f word _ accepts good
    have check : verifier (f,word) = true := accepts
    have failure : majorityFailureVerifier (f,word) = true := by
      simpa [verifier,(widthTest_iff f).mpr good.1,good.2.1] using check
    exact ternary_failure_sound (mix := BoundaryStates.majority) failure good.2.2
  · intro f fail
    by_cases width : widthTest f = true
    · by_cases zero : f.eval (fun _ => false) = true
      · have no : ¬ MajorityClosed (fun a => f.eval a = true) :=
          fun close => fail ⟨(widthTest_iff f).mp width,zero,close⟩
        obtain ⟨word,length,all⟩ := ternary_failure_certificate (mix := BoundaryStates.majority) no
        refine ⟨word,by simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using length,?_⟩
        intro pad
        simpa [verifier,width,zero,majorityFailureVerifier] using all pad
      · exact ⟨[],by simp,fun pad => by simp [verifier,width,zero]⟩
    · exact ⟨[],by simp,fun pad => by simp [verifier,width]⟩

theorem knownModelMajority_coNPComplete : coNPComplete encCNF KnownModelMajority :=
  ⟨mem_coNP.mpr (mem_NP.mpr ⟨_,_,verifier_poly,verifies_complement⟩),knownModelMajority_coNPHard⟩

end CanonicalResidual.SemanticBinary

#print axioms CanonicalResidual.SemanticBinary.exact_binary_iff
#print axioms CanonicalResidual.SemanticBinary.verifier_poly
#print axioms CanonicalResidual.SemanticBinary.knownModelMajority_coNPComplete
