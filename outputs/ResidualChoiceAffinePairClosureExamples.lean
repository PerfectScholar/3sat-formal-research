import ResidualChoiceAffinePairClosureNative
import ResidualChoiceAffinePairMasks

namespace CanonicalResidual.ProjectionWidth.AffinePairClosure.Examples

open Cslib.Logic.PL
open AffinePhaseClosure (cofactor failed)
open Masks
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)

def edge (x y u : Nat) (same : Bool) : List Mask :=
  [⟨(x,true),(y,!same),u,u+1,u+2⟩,⟨(x,false),(y,same),u,u+1,u+2⟩]

def masks (even : Bool) : List Mask :=
  edge 1 2 10 false ++ edge 2 3 13 false ++ edge 1 3 16 even

def triangle (even : Bool) : CNF Nat := Masks.source (masks even)

theorem triangle_width (even : Bool) : ∀ r ∈ triangle even, r.length = 3 := by
  intro r hr
  obtain ⟨m,_,used⟩ := List.mem_flatMap.mp hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> rfl

private theorem triangle_legal (even : Bool) : ∀ m ∈ masks even, Legal m := by
  cases even <;> simp [masks,edge,Legal]

private theorem triangle_fresh (even : Bool) : Fresh (masks even) := by
  have checked : (masks even).all (fun m => (aux m).all (fun v =>
      !(Masks.visible (masks even)).vars.contains v)) = true := by
    cases even <;> decide +kernel
  intro m hm v hv named
  have clear := List.all_eq_true.mp (List.all_eq_true.mp checked m hm) v hv
  have used := List.contains_iff_mem.mpr named
  simp only [used,Bool.not_true,Bool.false_eq_true] at clear

private theorem odd_visible_unsat : ¬ (Masks.visible (masks false)).Satisfiable := by
  rintro ⟨a,model⟩
  cases x : a 1 <;> cases y : a 2 <;> cases z : a 3 <;>
    simp_all [Masks.visible,masks,edge,ports,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem even_sat : (triangle true).Satisfiable := by
  apply (source_sat (triangle_fresh true)).mpr
  exact ⟨fun v => v == 2,by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 47000000 in
theorem odd_unary_tests :
    AffinePhaseClosure.refutes (triangle false) = false ∧
      AffinePhaseClosure.findFailed (triangle false) = none := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 47000000 in
theorem even_unary_tests :
    AffinePhaseClosure.refutes (triangle true) = false ∧
      AffinePhaseClosure.findFailed (triangle true) = none := by
  decide +kernel

theorem unary_fixed (even : Bool) : AffinePhaseClosure.close (triangle even) = triangle even := by
  have both : AffinePhaseClosure.refutes (triangle even) = false ∧
      AffinePhaseClosure.findFailed (triangle even) = none := by
    cases even
    · exact odd_unary_tests
    · exact even_unary_tests
  have fixed : AffinePhaseClosure.step (triangle even) = triangle even := by
    simp [AffinePhaseClosure.step,both.1,both.2]
  rw [AffinePhaseClosure.close_iterate,Function.iterate_fixed fixed]

private def mixedOpen (f : CNF Nat) (x y : Nat) : Bool :=
  !(failed (cofactor f (x,true)) (y,false) || failed (cofactor f (x,false)) (y,true))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 23000000 in
theorem odd_inequality_phases_survive :
    mixedOpen (triangle false) 1 2 = true ∧ mixedOpen (triangle false) 1 3 = true ∧
      mixedOpen (triangle false) 2 3 = true := by
  decide +kernel

theorem odd_binary_refutes : binaryReject (strengthen (triangle false)) = true := by
  cases test : binaryReject (strengthen (triangle false))
  · have yes := (covered_binary_exact (triangle_legal false) (triangle_fresh false)).mp test
    exact (odd_visible_unsat ((source_sat (triangle_fresh false)).mp yes)).elim
  · rfl

theorem odd_rejected : reject (triangle false) = true := by
  simp [reject,unary_fixed,odd_unary_tests.1,finish,odd_binary_refutes]

theorem odd_before_cover : rejectBeforeCover (triangle false) = true := by
  simp [rejectBeforeCover,odd_rejected]

private theorem core_of_visible {r : Clause Nat} (seen : r ∈ Masks.visible (masks true)) :
    r ∈ SignedSaturation.smallRows (strengthen (triangle true)) :=
  learned_in_smallRows (recovered_all (triangle_legal true) seen)

private theorem opposite_of_clauses {f : CNF Nat} {u v : Nat}
    (pos : [(u,true),(v,true)] ∈ SignedSaturation.smallRows f)
    (neg : [(u,false),(v,false)] ∈ SignedSaturation.smallRows f)
    (a : Nat → Bool) (model : (SignedSaturation.smallRows f).eval a = true) :
    a u = signedValue (a v) true := by
  have x := (CNF.eval_eq_true_iff ..).mp model _ pos
  have y := (CNF.eval_eq_true_iff ..).mp model _ neg
  cases hu : a u <;> cases hv : a v <;>
    simp_all [signedValue,Clause.eval_cons,Literal.eval]

private theorem graph_link {f : CNF Nat} {u v : Nat}
    (pos : [(u,true),(v,true)] ∈ SignedSaturation.smallRows f)
    (neg : [(u,false),(v,false)] ∈ SignedSaturation.smallRows f) :
    HornPair.representative f (SemanticSupport.BinaryQuotient.edges f) u =
      HornPair.representative f (SemanticSupport.BinaryQuotient.edges f) v := by
  have hasU : u ∈ (SignedSaturation.smallRows f).vars := CNF.mem_vars.mpr ⟨_,pos,true,by simp⟩
  have hasV : v ∈ (SignedSaturation.smallRows f).vars := CNF.mem_vars.mpr ⟨_,pos,true,by simp⟩
  exact SemanticSupport.BinaryQuotient.shared_representative hasU hasV (opposite_of_clauses pos neg)

theorem even_shares_three :
    let f := strengthen (triangle true)
    let rep := HornPair.representative f (SemanticSupport.BinaryQuotient.edges f)
    rep 1 = rep 2 ∧ rep 2 = rep 3 := by
  have pos12 : [(1,true),(2,true)] ∈ Masks.visible (masks true) := by decide +kernel
  have neg12 : [(1,false),(2,false)] ∈ Masks.visible (masks true) := by decide +kernel
  have pos23 : [(2,true),(3,true)] ∈ Masks.visible (masks true) := by decide +kernel
  have neg23 : [(2,false),(3,false)] ∈ Masks.visible (masks true) := by decide +kernel
  exact ⟨graph_link (core_of_visible pos12) (core_of_visible neg12),
    graph_link (core_of_visible pos23) (core_of_visible neg23)⟩

theorem even_binary_feasible : binaryReject (strengthen (triangle true)) = false :=
  (covered_binary_exact (triangle_legal true) (triangle_fresh true)).mpr even_sat

theorem even_contracts : (contract (triangle true)).numVars + 2 ≤ (triangle true).numVars ∧
    (contract (triangle true)).Satisfiable := by
  let gone : Finset Nat := {2,3}
  have before : gone ⊆ (triangle true).vars.toFinset := by
    dsimp [gone]
    decide +kernel
  have stays : 1 ∈ (triangle true).vars.toFinset \ gone := by
    dsimp [gone]
    decide +kernel
  have agrees : ∀ v ∈ gone, ∃ w ∈ (triangle true).vars.toFinset \ gone,
      representative (triangle true) v = representative (triangle true) w := by
    intro v hv
    have which : v = 2 ∨ v = 3 := by simpa [gone] using hv
    refine ⟨1,stays,?_⟩
    rcases which with rfl | rfl
    · exact even_shares_three.1.symm
    · exact (even_shares_three.1.trans even_shares_three.2).symm
  have count : gone.card = 2 := by
    dsimp [gone]
    decide +kernel
  exact ⟨by simpa only [count] using contract_reuses before agrees,(contract_sat _).mpr even_sat⟩

end CanonicalResidual.ProjectionWidth.AffinePairClosure.Examples
