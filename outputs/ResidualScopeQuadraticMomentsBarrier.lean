import ResidualScopeQuadraticMomentsNative
import ResidualScopeAffineFeedbackBarrier

/-! The ordinary pure NAE encodings have universal relaxed pair coordinates. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity
open SharedSelectors (Lit)

def formalMoments (i : Nat) : Bool := i % 2 == 1

theorem formalMoments_pair (x y : Nat) :
    formalMoments (pair x y) = decide (x ≠ y) := by
  by_cases h : x = y
  · simp [pair,h,formalMoments,atom]
  · simp [pair,h,formalMoments,show ∀ n : Nat, (2*n+1) % 2 = 1 by omega]

private theorem formalMoments_atom (x : Nat) : formalMoments (atom x) = false := by
  simpa [pair] using formalMoments_pair x x

theorem common_sign {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (b : Bool) :
    (triangle (x,b) (y,b) (z,b)).Holds formalMoments := by
  simp only [triangle,addAtom,ite_true,AffineEquation.Holds,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,formalMoments_atom,formalMoments_pair,
    decide_eq_true xy,decide_eq_true xz,decide_eq_true yz]
  cases b <;> decide

private theorem flip_row (e : Finset Nat) (b : Bool) :
    GlobalCut.opposite (NAE.row e b) = NAE.row e (!b) := by
  simp only [GlobalCut.opposite,NAE.row,List.map_map,Function.comp_def]
  rfl

theorem pure_compile {edges : Hypergraph} (uniform : ThreeUniform edges) :
    SharedSelectors.compile (encode edges) = (encode edges).map (List.map SharedSelectors.lift) := by
  have width : SharedSelectors.widthCheck (encode edges) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (((uniform_encode edges uniform r hr).1).le))
  have paired {r : Clause Nat} (hr : r ∈ encode edges) :
      SharedSelectors.paired (encode edges) r = true := by
    obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
    unfold SharedSelectors.paired
    rw [flip_row]
    exact AffineCertificate.covers_of_mem (mem_encode.mpr ⟨e,he,!b,rfl⟩)
  have empty : SharedSelectors.keys (encode edges) = [] := by
    unfold SharedSelectors.keys
    have no : List.filter (SharedSelectors.needsGate (encode edges)) (encode edges) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [SharedSelectors.needsGate,paired hr])
    rw [no]
    rfl
  simp only [SharedSelectors.compile,width,ite_true,SharedSelectors.raw,empty,List.map_nil,List.nil_append]
  apply List.map_congr_left
  intro r hr
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (uniform_encode edges uniform r hr).1
  simp [SharedSelectors.payload,paired hr,SharedSelectors.slot,List.getD]

theorem pure_attempt_declines {edges : Hypergraph} (uniform : ThreeUniform edges) :
    attempt (encode edges) = none := by
  have model : (equations (SharedSelectors.compile (encode edges))).Holds formalMoments := by
    rw [pure_compile uniform]
    intro e he
    obtain ⟨r,tagged,rfl⟩ := List.mem_map.mp he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tagged
    obtain ⟨width,nodup,b,signs⟩ := uniform_encode edges uniform r hr
    obtain ⟨⟨x,bx⟩,⟨y,byy⟩,⟨z,bz⟩,rfl⟩ := List.length_eq_three.mp width
    have hx : bx = b := signs (x,bx) (by simp)
    have hy : byy = b := signs (y,byy) (by simp)
    have hz : bz = b := signs (z,bz) (by simp)
    subst bx byy bz
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
      not_or,List.nodup_nil,and_true] at nodup
    change (triangle (2*x,b) (2*y,b) (2*z,b)).Holds formalMoments
    exact common_sign (x := 2*x) (y := 2*y) (z := 2*z)
      (fun same => nodup.1.1 (by omega)) (fun same => nodup.1.2 (by omega))
      (fun same => nodup.2.1 (by omega)) b
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨formalMoments,model⟩
  simp [attempt,refutes,yes]

theorem common_sparse_incomplete : ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ ¬ f.Satisfiable ∧
    attempt f = none ∧ ScopeAffineFeedback.attempt f = none := by
  obtain ⟨es,uniform,expanded,bad⟩ := SparseConstruction.exists_expanding_uncolorable 4
  let f := encode es
  have width : ∀ r ∈ f, r.length = 3 := fun r used => (uniform_encode es uniform r used).1
  obtain ⟨fixed,live⟩ := ScopeAffineFeedback.expanded_nae_fixed uniform expanded
  have legacy : ScopeAffineFeedback.rejectEarly (ScopeConsistency.tables f) = false := by
    rw [ScopeAffineFeedback.rejectEarly_exact,ScopeAffineFeedback.reject,ScopeAffineFeedback.close,
      Function.iterate_fixed fixed]
    exact live
  refine ⟨f,width,?_,pure_attempt_declines uniform,by simp [ScopeAffineFeedback.attempt,legacy]⟩
  rintro ⟨a,ha⟩
  exact bad ⟨a,eval_encode.mp ha⟩

end CanonicalResidual.NAE.QuadraticMoments
