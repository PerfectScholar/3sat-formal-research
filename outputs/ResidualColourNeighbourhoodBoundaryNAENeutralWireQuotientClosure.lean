import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotient
import ResidualColourNeighbourhoodBoundaryNAEJointFixedGuard

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure

open Cslib.Logic.PL Cslib.Complexity
open ParityReach (Edge Reach)

set_option maxRecDepth 18000
set_option maxHeartbeats 1950000

private theorem empty_path {v : Nat} {target : ParityReach.Mark}
    (reach : Reach [] [(v,false)] target) : target = (v,false) := by
  induction reach with
  | start used => exact List.mem_singleton.mp used
  | step _ adjacent _ =>
    rcases (ParityReach.adjacent_iff ..).mp adjacent with forward | backward
    · exact (List.not_mem_nil forward).elim
    · exact (List.not_mem_nil backward).elim

private theorem empty_mark (v : Nat) (target : ParityReach.Mark) :
    target ∈ HornPair.relative [] v ↔ target = (v,false) := by
  rcases target with ⟨w,b⟩
  rw [HornPair.relative_iff]
  exact ⟨empty_path,fun eq => eq ▸ Reach.start (by simp)⟩

theorem assignment_empty (f : Formula) (v : Nat) : HornPair.assignmentAt f [] v = (v,false) := by
  let marks := HornPair.relative [] v
  have key {x : Nat} (used : HornPair.covered marks x = true) : x = v := by
    have present : (x,false) ∈ marks ∨ (x,true) ∈ marks := by
      simpa [HornPair.covered,Bool.or_eq_true] using used
    rcases present with p | n
    · exact congrArg Prod.fst ((empty_mark v (x,false)).mp p)
    · have impossible : true = false := congrArg Prod.snd ((empty_mark v (x,true)).mp n)
      contradiction
  have bit : marks.contains (v,true) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have impossible : true = false := congrArg Prod.snd ((empty_mark v (v,true)).mp (List.contains_iff_mem.mp yes))
    contradiction
  change ((HornPair.pick marks f.distinctVars).getD v,
      marks.contains ((HornPair.pick marks f.distinctVars).getD v,true)) = _
  cases hit : HornPair.pick marks f.distinctVars with
  | none => exact Prod.ext rfl bit
  | some x =>
    have eq := key (List.find?_some hit)
    subst x
    exact Prod.ext rfl bit

private theorem normalize_drops_tautology (f : Formula) :
    normalize (f.filter (fun r => !SignedPropagationSubstitution.tautology r)) = normalize f := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    have same : SignedPropagationSubstitution.tautology r = tautology r := rfl
    cases test : tautology r with
    | false =>
      simp only [List.filter_cons,same,test,Bool.not_false,ite_true]
      change clean r ++ normalize (f.filter (fun r => !SignedPropagationSubstitution.tautology r)) =
        clean r ++ normalize f
      rw [ih]
    | true =>
      simp only [List.filter_cons,same,test,Bool.not_true,Bool.false_eq_true,ite_false]
      change normalize (f.filter (fun r => !SignedPropagationSubstitution.tautology r)) = clean r ++ normalize f
      rw [ih]
      simp [clean,test]

theorem prepare_no_edges {f : Formula} (empty : edges f = []) : prepare f = normalize f := by
  have ok : consistent f = true := (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,by simp [paritySystem,empty,AffineSystem.Holds]⟩
  have still : ∀ r : Row, r.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt f [])) = r := by
    intro r
    induction r with
    | nil => rfl
    | cons l r ih =>
      rcases l with ⟨name,bit⟩
      simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,assignment_empty,ih]
  have mapStill : f.map (fun r => r.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt f []))) = f :=
    List.map_id'' still f
  simp only [prepare,ok,ite_true,compact,HornPair.quotientWith,empty,SignedPropagationSubstitution.rewrite,mapStill]
  exact normalize_drops_tautology f

theorem prepare_distinct (f : Formula) : DistinctNames (prepare f) := by
  unfold prepare
  split
  · exact normalize_distinct _
  · intro r used
    obtain rfl := List.mem_singleton.mp used
    exact List.nodup_nil

theorem prepare_fixed_of_empty {f : Formula} (formed : DistinctNames f) (empty : edges f = []) : prepare f = f := by
  rw [prepare_no_edges empty,JointFixed.normalize_unique formed]

theorem prepare_fixed_iff {f : Formula} (formed : DistinctNames f) : prepare f = f ↔ edges f = [] := by
  constructor
  · intro fixed
    by_contra notEmpty
    obtain ⟨e,used⟩ := List.exists_mem_of_ne_nil _ notEmpty
    have shrinks := prepare_strict used
    rw [fixed] at shrinks
    omega
  · exact prepare_fixed_of_empty formed

private theorem normalize_names (f : Formula) : (normalize f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,inNorm,b,live⟩ := CNF.mem_vars.mp used
  obtain ⟨q,src,placed⟩ := List.mem_flatMap.mp inNorm
  unfold clean at placed
  split at placed
  · contradiction
  · obtain rfl := List.mem_singleton.mp placed
    exact CNF.mem_vars.mpr ⟨q,src,b,List.mem_dedup.mp live⟩

private theorem normalize_num (f : Formula) : (normalize f).numVars ≤ f.numVars :=
  Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (normalize_names f (List.mem_toFinset.mp h)))

theorem rounds_terminal (f : Formula) (formed : DistinctNames f) (k : Nat) (enough : f.numVars ≤ k) :
    edges (prepare^[k] f) = [] := by
  induction k generalizing f with
  | zero =>
    by_contra notEmpty
    have before : edges f ≠ [] := notEmpty
    obtain ⟨e,used⟩ := List.exists_mem_of_ne_nil _ before
    have drops := prepare_strict used
    omega
  | succ k ih =>
    by_cases empty : edges f = []
    · rwa [Function.iterate_fixed (prepare_fixed_of_empty formed empty)]
    · obtain ⟨e,used⟩ := List.exists_mem_of_ne_nil _ empty
      have smaller := prepare_strict used
      rw [Function.iterate_succ_apply]
      exact ih (prepare f) (prepare_distinct f) (by omega)

def close (f : Formula) : Formula := prepare^[f.numVars] (normalize f)

theorem close_terminal (f : Formula) : edges (close f) = [] :=
  rounds_terminal (normalize f) (normalize_distinct f) f.numVars (normalize_num f)

theorem rounds_sat (f : Formula) (k : Nat) : (prepare^[k] f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (prepare f)).trans (prepare_sat f)

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable :=
  (rounds_sat _ _).trans (exists_congr (fun a => normalize_exact a f))

def lift (k : Nat) (f : Formula) (a : Nat → Bool) : Nat → Bool :=
  match k with
  | 0 => a
  | n+1 => SignedPropagationSubstitution.restore (assignment f) (lift n (prepare f) a)

theorem rounds_project (f : Formula) (k : Nat) (a : Nat → Bool) :
    (prepare^[k] f).evalNAE a = true ↔ f.evalNAE (lift k f a) = true := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (prepare f)).trans (prepare_projects f (lift k (prepare f) a))

theorem close_projects (f : Formula) (a : Nat → Bool) :
    (close f).evalNAE a = true ↔ f.evalNAE (lift f.numVars (normalize f) a) = true :=
  (rounds_project _ _ _).trans (normalize_exact _ f)

#print axioms prepare_no_edges
#print axioms close_terminal
#print axioms close_sat
#print axioms close_projects

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure
