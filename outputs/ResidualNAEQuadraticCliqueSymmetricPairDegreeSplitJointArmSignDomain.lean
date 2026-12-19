import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairZeroDiagCore

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def signFillOne (m : Model) (u : Nat) (s : Nat→Int) : Nat→Int :=
  if s u=0 then updateSpin s u (if 0≤fieldRows (incidentRows m u) s then -1 else 1)
  else s

theorem sign_fill_one_valid (m : Model) (u : Nat) {s : Nat→Int} (valid : Ternary s) :
    Ternary (signFillOne m u s) := by
  unfold signFillOne
  split
  · apply update_ternary valid
    split <;> simp [SpinValue]
  · exact valid

theorem sign_fill_one_nonzero (m : Model) (u : Nat) {s : Nat→Int} (_valid : Ternary s) :
    signFillOne m u s u≠0 := by
  unfold signFillOne
  by_cases h : s u=0
  · simp [h,updateSpin]
    split <;> decide
  · simp [h]

theorem sign_fill_one_preserves (m : Model) (u : Nat) {s : Nat→Int} {i : Nat} (nz : s i≠0) :
    signFillOne m u s i=s i := by
  unfold signFillOne
  by_cases h : s u=0
  · have ne : i≠u := by intro eq; exact nz (eq ▸ h)
    simp [h,updateSpin,ne]
  · simp [h]

theorem sign_fill_one_energy (m : Model) (u : Nat) {s : Nat→Int} (diag : localDiag m u≤0) :
    energy m (signFillOne m u s)≤energy m s := by
  unfold signFillOne
  by_cases h : s u=0
  · rw [ite_eq_left h]
    by_cases positive : 0≤fieldRows (incidentRows m u) s
    · rw [ite_eq_left positive]
      have delta := energy_update_delta m u s (-1)
      simp [h] at delta
      omega
    · rw [ite_eq_right positive]
      have delta := energy_update_delta m u s 1
      simp [h] at delta
      omega
  · simp [h]

def signFill (m : Model) (us : List Nat) (s : Nat→Int) : Nat→Int :=
  us.foldr (fun u t=>signFillOne m u t) s

theorem sign_fill_properties (m : Model) (us : List Nat) {s : Nat→Int} (valid : Ternary s)
    (diag : ∀ u∈us,localDiag m u≤0) :
    Ternary (signFill m us s) ∧ energy m (signFill m us s)≤energy m s ∧
      (∀ u∈us,signFill m us s u≠0) := by
  induction us with
  | nil => exact ⟨valid,le_rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨tv,te,tn⟩ := ih (fun v vm=>diag v (List.mem_cons_of_mem _ vm))
    let t := signFill m us s
    change Ternary (signFillOne m u t) ∧ energy m (signFillOne m u t)≤energy m s ∧ _
    refine ⟨sign_fill_one_valid m u tv,(sign_fill_one_energy m u (diag u List.mem_cons_self)).trans te,?_⟩
    intro v mem
    change signFillOne m u t v≠0
    rcases List.mem_cons.mp mem with rfl|vm
    · exact sign_fill_one_nonzero m _ tv
    · rw [sign_fill_one_preserves m u (tn v vm)]
      exact tn v vm

theorem model_energy_agrees_names (m : Model) {s t : Nat→Int}
    (agrees : ∀ u∈modelNames m,t u=s u) : energy m t=energy m s := by
  unfold energy
  congr 1 <;> congr 1
  · apply List.map_congr_left
    intro d mem
    simp [unary,agrees d.1 (model_name_iff.mpr (Or.inl ⟨d,mem,rfl⟩))]
  · apply List.map_congr_left
    intro w mem
    simp [bond,agrees w.1.1 (model_name_iff.mpr (Or.inr ⟨w,mem,Or.inl rfl⟩)),
      agrees w.1.2 (model_name_iff.mpr (Or.inr ⟨w,mem,Or.inr rfl⟩))]

theorem nonpositive_diag_sign_extension (m : Model) {s : Nat→Int} (valid : Ternary s)
    (diag : ∀ u∈modelNames m,localDiag m u≤0) :
    ∃ t : Nat→Int,SignSpins t ∧ energy m t≤energy m s := by
  let t := signFill m (modelNames m) s
  obtain ⟨tv,te,tn⟩ := sign_fill_properties m (modelNames m) valid diag
  let out := fun u=>if u∈modelNames m then t u else 1
  refine ⟨out,?_,?_⟩
  · intro u
    by_cases um : u∈modelNames m
    · have nz := tn u um
      have h := tv u
      change t u≠0 at nz
      change t u=(-1)∨t u=0∨t u=1 at h
      simp only [out,um,ite_true]
      rcases h with h|h|h
      · exact Or.inl h
      · exact False.elim (nz h)
      · exact Or.inr h
    · simp [out,um]
  · have eq : energy m out=energy m t :=
      model_energy_agrees_names m (fun u um=>by simp [out,um])
    exact eq.le.trans te

theorem nonpositive_diag_sign_feasible (p : ThresholdModel)
    (diag : ∀ u∈modelNames p.1,localDiag p.1 u≤0) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,SignSpins s ∧ energy p.1 s<p.2 := by
  constructor
  · rintro ⟨s,valid,paid⟩
    obtain ⟨t,tv,te⟩ := nonpositive_diag_sign_extension p.1 valid diag
    exact ⟨t,tv,te.trans_lt paid⟩
  · rintro ⟨s,valid,paid⟩
    exact ⟨s,sign_ternary valid,paid⟩

def signDomainEnergy (p : ThresholdModel) : Energy :=
  (p.2-(p.1.1.map Prod.snd).sum-1,p.1.2)

def signOfBool (a : Nat→Bool) (i : Nat) : Int := if a i then 1 else -1

theorem sign_of_bool_valid (a : Nat→Bool) : SignSpins (signOfBool a) := by
  intro i
  cases h : a i <;> simp [signOfBool,h]

theorem sign_model_bool_energy (m : Model) (a : Nat→Bool) :
    energy m (signOfBool a)=(m.1.map Prod.snd).sum+Iteration.evalInteger m.2 a := by
  unfold energy Iteration.evalInteger
  congr 1 <;> congr 1
  · apply List.map_congr_left
    intro d _
    cases h : a d.1 <;> simp [unary,signOfBool,h]
  · apply List.map_congr_left
    intro w _
    cases h : a w.1.1 <;> cases k : a w.1.2 <;> simp [bond,signOfBool,intSpin,h,k]

theorem sign_domain_energy_exact (p : ThresholdModel)
    (diag : ∀ u∈modelNames p.1,localDiag p.1 u≤0) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔ Iteration.Feasible (signDomainEnergy p) := by
  rw [nonpositive_diag_sign_feasible p diag]
  constructor
  · rintro ⟨s,valid,paid⟩
    let a : Nat→Bool := fun i=>s i==1
    have eq : signOfBool a=s := by
      funext i
      rcases valid i with h|h <;> simp [signOfBool,a,h]
    have e := sign_model_bool_energy p.1 a
    rw [eq] at e
    refine ⟨a,?_⟩
    rw [← Iteration.evalInteger_exact]
    change (Iteration.evalInteger p.1.2 a:ℚ)≤((p.2-(p.1.1.map Prod.snd).sum-1:Int):ℚ)
    exact_mod_cast (show Iteration.evalInteger p.1.2 a≤p.2-(p.1.1.map Prod.snd).sum-1 by omega)
  · rintro ⟨a,h⟩
    refine ⟨signOfBool a,sign_of_bool_valid a,?_⟩
    rw [← Iteration.evalInteger_exact] at h
    change (Iteration.evalInteger p.1.2 a:ℚ)≤((p.2-(p.1.1.map Prod.snd).sum-1:Int):ℚ) at h
    have le : Iteration.evalInteger p.1.2 a≤p.2-(p.1.1.map Prod.snd).sum-1 := by exact_mod_cast h
    rw [sign_model_bool_energy]
    omega

#print axioms nonpositive_diag_sign_extension
#print axioms sign_domain_energy_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
