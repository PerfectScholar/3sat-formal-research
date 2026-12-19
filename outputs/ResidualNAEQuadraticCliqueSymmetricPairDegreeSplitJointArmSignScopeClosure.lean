import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignScopeLattice

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def scopedFeasible (p : ThresholdModel) (ns : List Nat) : Prop :=
  ∃ s : Nat→Int,Ternary s ∧ signScopeHolds ns s ∧ energy p.1 s<p.2

theorem sign_fill_one_field_energy (m : Model) (u : Nat) {s : Nat→Int}
    (diag : localDiag m u≤((fieldRows (incidentRows m u) s).natAbs:Int)) :
    energy m (signFillOne m u s)≤energy m s := by
  unfold signFillOne
  by_cases h : s u=0
  · rw [ite_eq_left h]
    by_cases positive : 0≤fieldRows (incidentRows m u) s
    · rw [ite_eq_left positive]
      have delta := energy_update_delta m u s (-1)
      simp [h] at delta
      rw [Int.natAbs_of_nonneg positive] at diag
      omega
    · rw [ite_eq_right positive]
      have delta := energy_update_delta m u s 1
      simp [h] at delta
      rw [Int.natCast_natAbs,abs_of_neg (by omega)] at diag
      omega
  · simp [h]

def scopeCandidate (m : Model) (ns : List Nat) (u : Nat) : Bool :=
  !ns.contains u && decide (localDiag m u≤(scopeFieldLower ns m u:Int))

theorem scope_candidate_exact (m : Model) (ns : List Nat) (u : Nat) :
    scopeCandidate m ns u=true↔u∉ns ∧ localDiag m u≤(scopeFieldLower ns m u:Int) := by
  simp [scopeCandidate]

theorem scope_candidate_preserves (p : ThresholdModel) (ns : List Nat) (u : Nat)
    (pass : scopeCandidate p.1 ns u=true) :
    scopedFeasible p (u::ns)↔scopedFeasible p ns := by
  constructor
  · rintro ⟨s,sv,scope,paid⟩
    exact ⟨s,sv,fun v vm=>scope v (List.mem_cons_of_mem _ vm),paid⟩
  · rintro ⟨s,sv,scope,paid⟩
    let t := signFillOne p.1 u s
    have h := (scope_candidate_exact p.1 ns u).mp pass
    have lb := scope_field_lower_sound ns p.1 u sv scope
    have diag : localDiag p.1 u≤((fieldRows (incidentRows p.1 u) s).natAbs:Int) :=
      h.2.trans (by exact_mod_cast lb)
    refine ⟨t,sign_fill_one_valid p.1 u sv,?_,(sign_fill_one_field_energy p.1 u diag).trans_lt paid⟩
    intro v vm
    rcases List.mem_cons.mp vm with rfl | vm
    · exact sign_fill_one_nonzero p.1 _ sv
    · change signFillOne p.1 u s v≠0
      rw [sign_fill_one_preserves p.1 u (scope v vm)]
      exact scope v vm

def scopeFind (m : Model) (ns : List Nat) : Option Nat :=
  (modelNames m).find? (scopeCandidate m ns)

def scopeAdvance (m : Model) (ns : List Nat) : List Nat :=
  (scopeFind m ns).elim ns (·::ns)

def scopeClosure (m : Model) : List Nat :=
  (scopeAdvance m)^[ (modelNames m).length ] []

theorem scope_find_some {m : Model} {ns : List Nat} {u : Nat} (hit : scopeFind m ns=some u) :
    u∈modelNames m ∧ scopeCandidate m ns u=true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some (p:=scopeCandidate m ns) hit⟩

theorem scope_advance_feasible (p : ThresholdModel) (ns : List Nat) :
    scopedFeasible p (scopeAdvance p.1 ns)↔scopedFeasible p ns := by
  cases h : scopeFind p.1 ns with
  | none => simp [scopeAdvance,h]
  | some u => simpa [scopeAdvance,h] using scope_candidate_preserves p ns u (scope_find_some h).2

theorem scope_advance_support (m : Model) {ns : List Nat}
    (nd : ns.Nodup) (sub : ns⊆modelNames m) :
    (scopeAdvance m ns).Nodup ∧ scopeAdvance m ns⊆modelNames m := by
  cases h : scopeFind m ns with
  | none => exact ⟨by simpa [scopeAdvance,h] using nd,by simpa [scopeAdvance,h] using sub⟩
  | some u =>
    obtain ⟨um,pass⟩ := scope_find_some h
    have away := ((scope_candidate_exact m ns u).mp pass).1
    rw [scopeAdvance,h]
    refine ⟨List.nodup_cons.mpr ⟨away,nd⟩,?_⟩
    intro v vm
    rcases List.mem_cons.mp vm with rfl|vm
    · exact um
    · exact sub vm

theorem scope_iterate_feasible (p : ThresholdModel) (ns : List Nat) (k : Nat) :
    scopedFeasible p ((scopeAdvance p.1)^[k] ns)↔scopedFeasible p ns := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',scope_advance_feasible,ih]

theorem scope_iterate_support (m : Model) (ns : List Nat) (k : Nat)
    (nd : ns.Nodup) (sub : ns⊆modelNames m) :
    ((scopeAdvance m)^[k] ns).Nodup ∧ (scopeAdvance m)^[k] ns⊆modelNames m := by
  induction k with
  | zero => exact ⟨nd,sub⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact scope_advance_support m ih.1 ih.2

theorem scope_closure_feasible (p : ThresholdModel) :
    scopedFeasible p (scopeClosure p.1)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  rw [scopeClosure,scope_iterate_feasible]
  simp [scopedFeasible,signScopeHolds]

theorem scope_iterate_terminal (m : Model) (ns : List Nat) (k : Nat)
    (nd : ns.Nodup) (sub : ns⊆modelNames m) (fuel : (modelNames m).length≤ns.length+k) :
    scopeFind m ((scopeAdvance m)^[k] ns)=none := by
  induction k generalizing ns with
  | zero =>
    cases h : scopeFind m ns with
    | none => exact h
    | some u =>
      have good := scope_advance_support m nd sub
      have len := good.1.length_le_of_subset good.2
      rw [scopeAdvance,h] at len
      simp at len
      omega
  | succ k ih =>
    cases h : scopeFind m ns with
    | none =>
      have fixed : scopeAdvance m ns=ns := by simp [scopeAdvance,h]
      rw [Function.iterate_fixed fixed,h]
    | some u =>
      have good := scope_advance_support m nd sub
      rw [Function.iterate_succ_apply]
      apply ih _ good.1 good.2
      rw [scopeAdvance,h]
      simp
      omega

theorem scope_closure_terminal (m : Model) : scopeFind m (scopeClosure m)=none :=
  scope_iterate_terminal m [] _ (by simp) (by simp) (by simp)

theorem scope_closure_obstruction (m : Model) {u : Nat} (um : u∈modelNames m)
    (missing : u∉scopeClosure m) :
    (scopeFieldLower (scopeClosure m) m u:Int)<localDiag m u := by
  have no := List.find?_eq_none.mp (scope_closure_terminal m) u um
  by_contra h
  exact no ((scope_candidate_exact m (scopeClosure m) u).mpr ⟨missing,by omega⟩)

def scopeComplete (m : Model) : Bool :=
  (modelNames m).all (fun u=>(scopeClosure m).contains u)

theorem scope_complete_exact (m : Model) : scopeComplete m=true↔modelNames m⊆scopeClosure m := by
  simp [scopeComplete,List.all_eq_true,List.subset_def]

theorem scoped_sign_witness {p : ThresholdModel} {ns : List Nat}
    (cover : modelNames p.1⊆ns) :
    scopedFeasible p ns↔∃ s : Nat→Int,SignSpins s ∧ energy p.1 s<p.2 := by
  constructor
  · rintro ⟨s,valid,scope,paid⟩
    let t := fun u=>if u∈modelNames p.1 then s u else 1
    refine ⟨t,?_,?_⟩
    · intro u
      by_cases um : u∈modelNames p.1
      · have nz := scope u (cover um)
        simp only [t,um,ite_true]
        rcases valid u with h|h|h
        · exact Or.inl h
        · exact (nz h).elim
        · exact Or.inr h
      · simp [t,um]
    · have eq : energy p.1 t=energy p.1 s :=
        model_energy_agrees_names p.1 (fun v vm=>by simp [t,vm])
      simpa [eq] using paid
  · rintro ⟨s,valid,paid⟩
    refine ⟨s,sign_ternary valid,?_,paid⟩
    intro u _
    rcases valid u with h|h <;> simp [h]

theorem sign_witness_energy_exact (p : ThresholdModel) :
    (∃ s : Nat→Int,SignSpins s ∧ energy p.1 s<p.2)↔Iteration.Feasible (signDomainEnergy p) := by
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

theorem scope_complete_sign_domain_exact (p : ThresholdModel) (complete : scopeComplete p.1=true) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔Iteration.Feasible (signDomainEnergy p) :=
  (scope_closure_feasible p).symm.trans
    ((scoped_sign_witness ((scope_complete_exact p.1).mp complete)).trans (sign_witness_energy_exact p))

def scopeMixedControl : Model := ([(1,2)],[((0,1),3)])

theorem scope_mixed_control : (scopeClosure scopeMixedControl).length=2 ∧
    scopeComplete scopeMixedControl=true ∧ localDiag scopeMixedControl 1=2 := by decide

#print axioms scope_candidate_preserves
#print axioms scope_closure_feasible
#print axioms scope_closure_terminal
#print axioms scope_closure_obstruction
#print axioms scope_complete_sign_domain_exact
#print axioms scope_mixed_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
