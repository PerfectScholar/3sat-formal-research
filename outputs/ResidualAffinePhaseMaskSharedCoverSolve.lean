import ResidualAffinePhaseMaskSharedCoverResidual

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

def guard (cap : Nat) (cache : Store) (c : Row) (rest : CNF Nat) : Bool := accepts cap (cache,(c,rest))

theorem guard_mono {cap : Nat} {q : Query} (c : Row) (small large : CNF Nat)
    (scope : large ⊆ q.2) (sub : small ⊆ large) :
    guard cap (buildCore (cap+1) q) c small = true → guard cap (buildCore (cap+1) q) c large = true := by
  intro yes
  obtain ⟨target,law⟩ := (accepts_exact (fun _ used => scope (sub used))).mp yes
  exact (accepts_exact scope).mpr ⟨target,hasWitness_mono sub law⟩

theorem witness_sound {cap : Nat} {F : AffineRows.Equations} {c : Row} {f : CNF Nat}
    (w : HasWitness cap F c f) (a : Assignment) (base : F.Holds a) (all : f.eval a = true) :
    c.eval a = true := by
  obtain ⟨g,_,uses,cover⟩ := w
  apply Bool.eq_true_of_not_eq_false
  intro denied
  have sat := (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp all r (uses hr))
  exact Bool.false_ne_true ((cover a base denied).symm.trans sat)

def contract (cap : Nat) (q : Query) : Query :=
  let cache := buildCore (cap+1) q
  (q.1,ThreeDenial.SafeSweep.run (guard cap cache) [] q.2)

theorem contract_sublist (cap : Nat) (q : Query) : (contract cap q).2.Sublist q.2 :=
  ThreeDenial.SafeSweep.sublist ..

theorem contract_exact (cap : Nat) (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (contract cap q) a ↔ AffineUnitPropagation.Holds q a := by
  have already (c : Row) (used : c ∈ ([] : CNF Nat) ++ q.2) : c ∈ q.2 := used
  have law (base : q.1.Holds a) := ThreeDenial.SafeSweep.exact_eval (test := guard cap (buildCore (cap+1) q)) a
    (fun _ _ scope hit yes => witness_sound ((accepts_exact scope).mp hit).2 a base yes) already
  exact ⟨fun ⟨base,rests⟩ => ⟨base,(law base).mp rests⟩,fun ⟨base,rests⟩ => ⟨base,(law base).mpr rests⟩⟩

def Stable (cap : Nat) (F : AffineRows.Equations) (f : CNF Nat) : Prop :=
  ∀ before c after, f = before ++ c::after → ¬ HasWitness cap F c (before ++ after)

theorem contract_stable (cap : Nat) (q : Query) : Stable cap q.1 (contract cap q).2 := by
  intro before c after splitAt witness
  have listed : c ∈ (contract cap q).2 := by rw [splitAt]; simp
  have names : (before ++ after) ⊆ q.2 := fun r hr => (contract_sublist cap q).subset (by
    rw [splitAt]
    simp only [List.mem_append,List.mem_cons] at hr ⊢
    tauto)
  have failed := ThreeDenial.SafeSweep.survivor (test := guard cap (buildCore (cap+1) q))
    (guard_mono (q := q)) (fun r (hr : r ∈ ([] : CNF Nat) ++ q.2) => hr) splitAt
  exact failed ((accepts_exact names).mpr ⟨(contract_sublist cap q).subset listed,witness⟩)

theorem contract_fixed_iff (cap : Nat) (q : Query) : contract cap q = q ↔ Stable cap q.1 q.2 := by
  constructor
  · intro same
    simpa only [same] using contract_stable cap q
  · intro stable
    have same := ThreeDenial.SafeSweep.fixed (test := guard cap (buildCore (cap+1) q))
      (guard_mono (q := q)) (fun r (hr : r ∈ ([] : CNF Nat) ++ q.2) => hr) (fun before c after eq yes => by
        have named : ([] : CNF Nat) ++ before ++ after ⊆ q.2 := by
          intro r hr
          rw [eq]
          simp only [List.nil_append,List.mem_append,List.mem_cons] at hr ⊢
          tauto
        exact stable before c after eq (by simpa using ((accepts_exact named).mp yes).2))
    exact Prod.ext rfl same

theorem contract_idempotent (cap : Nat) (q : Query) : contract cap (contract cap q) = contract cap q :=
  (contract_fixed_iff ..).mpr (contract_stable cap q)

def prepare (q : Query) : Query := contract 5 (Feedback.close (FourDenial.prepare q))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (contract_exact _ _ a).trans ((Feedback.close_exact _ a).trans (FourDenial.prepare_exact _ a))

def solve (q : Query) : Option Bool :=
  (DenialAntichain.attempt (prepare q)).orElse (fun _ => FourDenial.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases direct : DenialAntichain.attempt (prepare q) with
  | none => exact FourDenial.solve_exact (by simpa [solve,direct] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,direct] using hit
    subst b
    exact (DenialAntichain.attempt_exact direct).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : FourDenial.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases direct : DenialAntichain.attempt (prepare q) <;> simp [direct,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (FourDenial.solve_exact prior).symm
    cases a <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i checked
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp checked)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass
