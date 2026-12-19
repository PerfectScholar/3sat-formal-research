import ResidualAffineCoverAliasRelayDepth
import ResidualTwoRowBinaryTwinsNative
import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Relay

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual

namespace Batch

open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core

set_option maxRecDepth 7500
set_option maxHeartbeats 1100000

private abbrev C := encCNF
private abbrev O := encOption encBool

def body (p : Nat) : Clause Nat := [(p,false),(p+1,true)]

private theorem link_pair {p n : Nat} {r : Clause Nat} (used : r ∈ links p n) :
    ∃ q ≥ p,∃ b,r = linkRow q b ∧ linkRow q (!b) ∈ links p n := by
  induction n generalizing p with
  | zero => simp [links] at used
  | succ n ih =>
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨p,le_rfl,true,rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩
    rcases List.mem_cons.mp next with rfl | rest
    · exact ⟨p,le_rfl,false,rfl,List.mem_cons_self⟩
    · obtain ⟨q,lower,b,same,mate⟩ := ih rest
      exact ⟨q,by omega,b,same,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mate)⟩

private theorem body_in_learn {f : CNF Nat} {p : Nat} {b : Bool} (pos : 0 < p)
    (left : linkRow p b ∈ f) (right : linkRow p (!b) ∈ f) :
    body p ∈ Twin.BinaryConsequences.learn f := by
  refine Twin.BinaryConsequences.learn_exact.mpr
    ⟨linkRow p b,left,(0,b),by simp [linkRow],?_,rfl,linkRow p (!b),right,?_⟩
  · simp [Twin.BinaryConsequences.without,linkRow,body,pos.ne']
  · intro l hl
    simp only [linkRow,List.mem_cons,List.not_mem_nil,or_false] at hl
    simp only [Twin.opposite,body,List.mem_cons,List.not_mem_nil,or_false]
    tauto

private theorem body_inside {p : Nat} {b : Bool} : body p ⊆ linkRow p b := by
  intro l used
  simp only [body,linkRow,List.mem_cons,List.not_mem_nil,or_false] at used ⊢
  exact used.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem one_fold_binary {p : Nat} (pos : 0 < p) (n : Nat) {ext : CNF Nat}
    (thin : ∀ r ∈ ext,r.length ≤ 2) :
    ∀ r ∈ Twin.BinaryConsequences.foldRows (state p n ++ ext),r.length ≤ 2 := by
  let f := state p n ++ ext
  intro r used
  rcases List.mem_append.mp used with learned | retained
  · obtain ⟨_,_,_,_,_,size,_⟩ := Twin.BinaryConsequences.learn_exact.mp learned
    exact size.le
  · obtain ⟨source,kept⟩ := List.mem_filter.mp retained
    rcases List.mem_append.mp source with inState | inExt
    · cases n with
      | zero => simp [state] at inState
      | succ n =>
        rcases List.mem_cons.mp inState with rfl | next
        · exact Nat.le_refl 2
        rcases List.mem_cons.mp next with rfl | tail
        · exact Nat.le_refl 2
        obtain ⟨q,lower,b,rfl,mate⟩ := link_pair tail
        have mateSource : linkRow q (!b) ∈ f :=
          List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mate))
        have learned : body q ∈ Twin.BinaryConsequences.learn f :=
          body_in_learn (by omega) source mateSource
        have drops : (Twin.BinaryConsequences.learn f).any
            (fun d => Twin.BinaryConsequences.included (d,linkRow q b)) = true := List.any_eq_true.mpr
          ⟨body q,learned,Twin.BinaryConsequences.included_exact.mpr (body_inside (b := b))⟩
        change (!(Twin.BinaryConsequences.learn f).any
          (fun d => Twin.BinaryConsequences.included (d,linkRow q b))) = true at kept
        simp only [drops,Bool.not_true,Bool.false_eq_true] at kept
    · exact thin r inExt

private theorem link_eval (p : Nat) (a : Nat → Bool) :
    ((linkRow p true).eval a && (linkRow p false).eval a) = (!a p || a (p+1)) := by
  cases prev : a p <;> cases next : a (p+1) <;> cases helper : a 0 <;>
    simp [linkRow,Clause.eval_cons,Literal.eval,prev,next,helper]

private theorem link_successor {p : Nat} {a : Nat → Bool} (prev : a p = true)
    (pos : (linkRow p true).eval a = true) (neg : (linkRow p false).eval a = true) :
    a (p+1) = true := by
  have combined := link_eval p a
  simp [pos,neg,prev] at combined
  exact combined

private theorem force_suffix {p n : Nat} {a : Nat → Bool} (base : a p = true)
    (model : (links p n).eval a = true) (i : Nat) (hi : i ≤ n) : a (p+i) = true := by
  induction n generalizing p i with
  | zero =>
    have zero : i = 0 := by omega
    simpa [zero] using base
  | succ n ih =>
    cases i with
    | zero => simpa using base
    | succ i =>
      have ⟨left,right,rest⟩ : (linkRow p true).eval a = true ∧
          (linkRow p false).eval a = true ∧ (links (p+1) n).eval a = true := by
        simpa only [links,CNF.eval_cons,Bool.and_eq_true] using model
      have later := ih (link_successor base left right) rest i (by omega)
      rwa [show p + (i+1) = (p+1)+i by omega]

theorem state_forces {p n : Nat} {a : Nat → Bool} (model : (state p (n+1)).eval a = true)
    (i : Nat) (hi : i ≤ n) : a (p+i) = true := by
  have ⟨left,right,rest⟩ : (headRow p true).eval a = true ∧ (headRow p false).eval a = true ∧
      (links p n).eval a = true := by
    simpa only [state,CNF.eval_cons,Bool.and_eq_true] using model
  have base : a p = true := by
    by_contra off
    have zero : a p = false := Bool.eq_false_iff.mpr off
    cases helper : a 0 <;> simp [headRow,Clause.eval_cons,Literal.eval,helper,zero] at left right
  exact force_suffix base rest i hi

private theorem all_true (p n : Nat) : (state p n).eval (fun _ => true) = true := by
  have allLinks (p n : Nat) : (links p n).eval (fun _ => true) = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [links,linkRow,CNF.eval_cons,Clause.eval_cons,Literal.eval,ih]
  cases n with
  | zero => rfl
  | succ n => simp [state,headRow,CNF.eval_cons,Clause.eval_cons,Literal.eval,allLinks]

theorem state_sat (p n : Nat) : (state p n).Satisfiable := ⟨fun _ => true,all_true p n⟩

def denied (p n : Nat) : CNF Nat := state p (n+1) ++ [[(p+n,false)]]

theorem denied_unsat (p n : Nat) : ¬ (denied p n).Satisfiable := by
  rintro ⟨a,model⟩
  have every := (CNF.eval_eq_true_iff ..).mp model
  have track : (state p (n+1)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => every r (List.mem_append_left _ hr)
  have on := state_forces track n le_rfl
  have pin := every [(p+n,false)] (List.mem_append_right _ List.mem_cons_self)
  simp [Clause.eval_cons,Literal.eval,on] at pin

def attempt (f : CNF Nat) : Option Bool := SignedCount.binary (Twin.BinaryConsequences.foldRows f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (SignedCount.binary_exact answer).trans (Twin.BinaryConsequences.foldRows_sat f)

theorem attempt_total {p : Nat} (pos : 0 < p) (n : Nat) {ext : CNF Nat}
    (thin : ∀ r ∈ ext,r.length ≤ 2) : ∃ b,attempt (state p n ++ ext) = some b := by
  let folded := Twin.BinaryConsequences.foldRows (state p n ++ ext)
  have fits : AffineSignalProjection.fits folded = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (one_fold_binary pos n thin r hr)
  refine ⟨TwoSAT.solve folded,?_⟩
  change SignedCount.binary folded = some (TwoSAT.solve folded)
  simp only [SignedCount.binary,fits,ite_true]

theorem accepts {p : Nat} (pos : 0 < p) (n : Nat) : attempt (state p n) = some true := by
  obtain ⟨b,answer⟩ : ∃ b,attempt (state p n) = some b := by
    simpa using attempt_total pos n (ext := []) (by simp)
  exact ((attempt_exact answer).mpr (state_sat p n)) ▸ answer

theorem rejects {p : Nat} (pos : 0 < p) (n : Nat) : attempt (denied p n) = some false := by
  have tail : ∀ r ∈ ([[(p+n,false)]] : CNF Nat),r.length ≤ 2 := by simp
  obtain ⟨b,answer⟩ := attempt_total pos (n+1) tail
  have no : b ≠ true := fun eq => denied_unsat p n ((attempt_exact answer).mp eq)
  exact (Bool.eq_false_iff.mpr no) ▸ answer

theorem accepts_positive_terminal {p : Nat} (pos : 0 < p) (n : Nat) :
    attempt (state p (n+1) ++ [[(p+n,true)]]) = some true := by
  have tail : ∀ r ∈ ([[(p+n,true)]] : CNF Nat),r.length ≤ 2 := by simp
  obtain ⟨b,answer⟩ := attempt_total pos (n+1) tail
  have sat : (state p (n+1) ++ [[(p+n,true)]] : CNF Nat).Satisfiable :=
    ⟨fun _ => true,by simp [CNF.eval_append,all_true,CNF.eval_cons,Clause.eval_cons,Literal.eval]⟩
  exact ((attempt_exact answer).mpr sat) ▸ answer

theorem attempt_poly : ComputableInPolyTime attempt C O :=
  SignedCount.binary_poly.comp Twin.BinaryConsequences.foldRows_poly

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => LinearFuel.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => LinearFuel.run_exact) answer

theorem run_preserves {f : CNF Nat} {b : Bool} (old : LinearFuel.run f = some b) : run f = some b := by
  cases result : attempt f with
  | none => simp [run,result,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((attempt_exact result).trans (LinearFuel.run_exact old).symm)
    simp [run,result,same]

theorem run_poly : ComputableInPolyTime run C O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly LinearFuel.run_poly

end Batch
end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Relay
