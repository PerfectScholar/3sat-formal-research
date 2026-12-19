import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open Gram (Vector Weight)
open CliqueBalance.Recover.Scaled (reachSums reachStep reach_cons)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

def labels (s : TallyState) : List Nat := s.2.flatMap fun r=>rowNames r.1

theorem trim_scope (cap : Nat) (r q : TallyRow) (qm : q∈trimRow cap r) : rowNames q.1⊆rowNames r.1 := by
  simp only [trimRow] at qm
  split at qm
  · contradiction
  · split at qm
    · rcases List.mem_singleton.mp qm with rfl
      simp [rowNames,TallyProject.names]
    · rcases List.mem_singleton.mp qm with rfl
      exact fun _ h=>h

theorem step_scope (cap : Nat) (s : TallyState) : labels (step cap s)⊆labels s := by
  intro x xm
  obtain ⟨q,qm,live⟩ := List.mem_flatMap.mp xm
  obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp qm
  have prior := trim_scope cap r q hit live
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨o,om,eq⟩ := List.mem_map.mp (List.mem_dedup.mp vm)
  rw [←eq] at prior
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp om
  have before := (TallyProject.direction_names p.1).mem_iff.mp prior
  obtain ⟨raw,rawm,rfl⟩ := List.mem_map.mp pm
  have previous : x∈rowNames raw.1 :=
    ((List.filter_sublist (p:=fun p : Weight=>(outside s raw).contains p.1)).map Prod.fst).subset before
  exact List.mem_flatMap.mpr ⟨raw,rawm,previous⟩

theorem tick_scope (cap : Nat) (s : TallyState) : labels (tick cap s)⊆labels s := by
  simp only [tick]
  split
  · exact step_scope cap s
  · exact fun _ h=>h

theorem tick_rank (cap : Nat) (s : TallyState) : rank (tick cap s).2≤rank s.2 := by
  simp only [tick]
  split
  · omega
  · exact le_rfl

theorem tick_affine (cap : Nat) (s : TallyState) : (tick cap s).1=s.1 := by
  simp only [tick]
  split <;> rfl

theorem reach_length (cap : Nat) (v : Vector) : (TallyProject.reachable cap v).length≤cap+1 := by
  unfold TallyProject.reachable
  rw [List.length_map]
  cases h : Reach.magnitudes v with
  | nil => simp [reachSums]
  | cons w ws =>
    rw [reach_cons,reachStep]
    exact (List.length_filter_le _ _).trans_eq List.length_range

def DomainBound (cap : Nat) (r : TallyRow) : Prop := r.2.length≤cap+1 ∧ ∀ z∈r.2,|z|≤(cap:Int)

theorem trim_domain_bound (cap : Nat) (r q : TallyRow) (valid : TallyProject.Valid cap r) (qm : q∈trimRow cap r) :
    DomainBound cap q := by
  simp only [trimRow] at qm
  split at qm
  · contradiction
  · split at qm
    · rcases List.mem_singleton.mp qm with rfl
      simp [DomainBound]
    · rcases List.mem_singleton.mp qm with rfl
      refine ⟨(List.length_filter_le _ _).trans (reach_length cap r.1),?_⟩
      intro z zm
      have live := (List.mem_filter.mp zm).1
      obtain ⟨a,eq⟩ := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 z).mp live
      rw [←eq]
      exact (TallyProject.read_bound r.1 a).trans (by exact_mod_cast valid.2)

theorem step_domain_bound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (r : TallyRow)
    (rm : r∈(step cap s).2) : DomainBound cap r := by
  obtain ⟨q,qm,hit⟩ := List.mem_flatMap.mp rm
  exact trim_domain_bound cap q r (normalize_all_valid cap _ (project_valid cap s valid) q qm) hit

theorem iterate_invariants (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    let out := (tick cap)^[n] s
    labels out⊆labels s ∧ rank out.2≤rank s.2 ∧ out.1=s.1 ∧
      (out=s ∨ ∀ r∈out.2,DomainBound cap r) := by
  induction n with
  | zero => exact ⟨fun _ h=>h,le_rfl,rfl,Or.inl rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let p := (tick cap)^[n] s
    have ⟨scope,size,linear,domain⟩ := ih
    refine ⟨fun _ h=>scope (tick_scope cap p h),(tick_rank cap p).trans size,(tick_affine cap p).trans linear,?_⟩
    change tick cap p=s ∨ ∀ r∈(tick cap p).2,DomainBound cap r
    by_cases strict : rank (step cap p).2<rank p.2
    · right
      rw [show tick cap p=step cap p by simp [tick,strict]]
      exact step_domain_bound cap p (iterate_valid cap n s valid)
    · rw [show tick cap p=p by simp [tick,strict]]
      exact domain

#print axioms step_scope
#print axioms step_domain_bound
#print axioms iterate_invariants

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure
