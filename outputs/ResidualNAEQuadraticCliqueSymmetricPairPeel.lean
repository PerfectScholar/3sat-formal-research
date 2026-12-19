import ResidualNAEQuadraticCliqueSymmetricPairPeelAlgebra

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel

open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 2600000

abbrev State := List Coupling × List Key

def paidState (s : State) (root : Key) (branch : List Key) (spend : Int) : State :=
  (setLock s.1 root (lock s.1 root+spend),root :: without (s.2.erase root) branch)

def offer (s : State) (root : Key) (branch : List Key) : Option State :=
  (debit s.1 root branch).bind (fun m =>
    let spend := m/2
    if !branch.isEmpty && decide (0 ≤ spend) && decide (lock s.1 root + spend ≤ 0) then
      some (paidState s root branch spend)
    else none)

def atRoot (s : State) (root : Key) : Option State :=
  (branches s.1 (s.2.erase root)).findSome? (offer s root)

def next (s : State) : Option State :=
  if symmetricBias s.1 s.2 then s.2.findSome? (atRoot s) else none

def step (s : State) : State := (next s).getD s

def close (s : State) : State := step^[s.2.length] s

theorem next_data {s out : State} (found : next s = some out) :
    ∃ root ∈ s.2, ∃ branch ∈ branches s.1 (s.2.erase root), ∃ m : Int,
      symmetricBias s.1 s.2 = true ∧ debit s.1 root branch = some m ∧
      branch ≠ [] ∧ 0 ≤ m/2 ∧ lock s.1 root+m/2 ≤ 0 ∧ out = paidState s root branch (m/2) := by
  unfold next at found
  split at found
  next sym =>
    obtain ⟨front,root,back,order,attempt,_⟩ := List.findSome?_eq_some_iff.mp found
    have root_seen : root ∈ s.2 := by rw [order]; exact List.mem_append_right _ List.mem_cons_self
    unfold atRoot at attempt
    obtain ⟨front,branch,back,order,paid,_⟩ := List.findSome?_eq_some_iff.mp attempt
    have chosen : branch ∈ branches s.1 (s.2.erase root) := by
      rw [order]
      exact List.mem_append_right _ List.mem_cons_self
    unfold offer at paid
    obtain ⟨m,certificate,decision⟩ := Option.bind_eq_some_iff.mp paid
    dsimp only at decision
    split at decision
    next accept =>
      obtain ⟨quotient,last⟩ := Bool.and_eq_true_iff.mp accept
      obtain ⟨nonempty,nonneg⟩ := Bool.and_eq_true_iff.mp quotient
      have progress : branch ≠ [] := by
        intro eq
        subst branch
        cases nonempty
      exact ⟨root,root_seen,branch,chosen,m,sym,certificate,progress,of_decide_eq_true nonneg,
        of_decide_eq_true last,(Option.some.inj decision).symm⟩
    next => cases decision
  next => cases found

theorem paid_roster_perm {s : State} {root : Key} (seen : root ∈ s.2) :
    (endpoints s.2).Perm (endpoints (root::s.2.erase root)) :=
  (List.perm_cons_erase seen).flatMap_right _

theorem next_nodup {s out : State} (nd : (endpoints s.2).Nodup) (hit : next s = some out) :
    (endpoints out.2).Nodup := by
  obtain ⟨root,seen,branch,_,m,_,_,_,_,_,rfl⟩ := next_data hit
  have moved := (paid_roster_perm seen).nodup_iff.mp nd
  exact moved.sublist ((List.Sublist.cons_cons root (List.filter_sublist)).flatMap _)

theorem next_lower {s out : State} (nd : (endpoints s.2).Nodup) (hit : next s = some out)
    (a : Nat → Bool) : defectEnergy out.1 out.2 a ≤ defectEnergy s.1 s.2 a := by
  obtain ⟨p,seen,branch,chosen,m,sym,certificate,_,_,_,rfl⟩ := next_data hit
  let tail := s.2.erase p
  let kept := without tail branch
  have tail_nd : (endpoints tail).Nodup := nd.sublist (List.erase_sublist.flatMap _)
  have lower := half_debit_sound s.1 p (branch_endpoints chosen tail_nd) certificate a
  have split : branchEnergy s.1 p (s.2.erase p) a =
      branchEnergy s.1 p branch a + branchEnergy s.1 p kept a := branch_split s.1 p chosen a
  have moved := defect_perm (List.perm_cons_erase seen) sym a
  have sub : kept.Sublist (s.2.erase p) := List.filter_sublist
  have payment := paid_defect s.1 nd seen sub (m/2) a
  change defectEnergy (setLock s.1 p (lock s.1 p+m/2)) (p::kept) a ≤ defectEnergy s.1 s.2 a
  rw [payment,moved,root_decomposition,root_decomposition,split]
  linarith only [lower]

theorem iterate_lower (s : State) (nd : (endpoints s.2).Nodup) (i : Nat) (a : Nat → Bool) :
    (endpoints ((step^[i] s).2)).Nodup ∧
      defectEnergy (step^[i] s).1 (step^[i] s).2 a ≤ defectEnergy s.1 s.2 a := by
  induction i with
  | zero => exact ⟨nd,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases h : next (step^[i] s) with
    | none => simpa only [step,h,Option.getD_none] using ih
    | some out =>
      simpa only [step,h,Option.getD_some] using
        (And.intro (next_nodup ih.1 h) ((next_lower ih.1 h a).trans ih.2))

def iteratedCheck (es : List Coupling) (ps : List Key) : Bool :=
  let reduced := close (es,ps)
  combinedRootCheck es ps || combinedRootCheck reduced.1 reduced.2

private theorem combined_safe (es : List Coupling) (ps : List Key) (nd : (endpoints ps).Nodup)
    (good : combinedRootCheck es ps = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a := by
  rcases Bool.or_eq_true_iff.mp good with early | root
  · rcases Bool.or_eq_true_iff.mp early with matrix | cut
    · exact MatrixGuard.check_sound es ps matrix a
    · exact support_check_sound es nd cut a
  · exact root_check_sound es ps nd root a

theorem iterated_check_sound (es : List Coupling) (ps : List Key) (nd : (endpoints ps).Nodup)
    (hit : iteratedCheck es ps = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a := by
  rcases Bool.or_eq_true_iff.mp hit with original | remaining
  · exact combined_safe es ps nd original a
  · have invariant := iterate_lower (es,ps) nd ps.length a
    exact (combined_safe _ _ invariant.1 remaining a).trans invariant.2

def recognizeAfterPeel := recognizeWith iteratedCheck

theorem recognize_after_peel_exact {e q : Energy} (hit : recognizeAfterPeel e = some q) :
    Feasible q ↔ Feasible e :=
  recognize_with_exact iterated_check_sound hit

#print axioms next_lower
#print axioms iterate_lower
#print axioms iterated_check_sound
#print axioms recognize_after_peel_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel
