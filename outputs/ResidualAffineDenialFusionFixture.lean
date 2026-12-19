import ResidualAffineHornFused
import ResidualAffineDisjointCoverFixture

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

def leader : Clause Nat := [(0,true)]

def nested (n : Nat) : CNF Nat := leader :: (List.range n).map fun i => [(0,true),(i+1,true)]

private theorem cuts_head (c : Clause Nat) (f : CNF Nat) :
    ∃ tail, cuts (c::f) = (c,f)::tail := by
  unfold cuts
  rw [List.zipIdx_cons,List.map_cons]
  exact ⟨_,rfl⟩

private theorem pairs_head (c d : Clause Nat) (f : CNF Nat) :
    ∃ tail, pairs (c::d::f) = ((c,d),f)::tail := by
  obtain ⟨first,hfirst⟩ := cuts_head c (d::f)
  obtain ⟨second,hsecond⟩ := cuts_head d f
  unfold pairs
  rw [hfirst,List.flatMap_cons]
  change ∃ tail, ((cuts (d::f)).map _) ++ _ = ((c,d),f)::tail
  rw [hsecond,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

private theorem step_absorbs {ctx : Context} {c d : Clause Nat} {rest : CNF Nat}
    (nested : containsDenial (ctx.1,(d,c)) = true) : step ctx (c::d::rest) = c::rest := by
  have valid : fuses ((ctx.1,(c,d)),c) = true := (fuses_exact _ _ _ _).mpr fun a ha => by
    cases hc : c.eval a with
    | false => rfl
    | true =>
      cases hd : d.eval a with
      | true => rfl
      | false => exact Bool.noConfusion (((containsDenial_exact _ _ _).mp nested a ha hd).symm.trans hc)
  have chosen : tryPair (ctx,(c,d)) = some c := by
    unfold tryPair
    exact List.find?_cons_of_pos valid
  obtain ⟨tail,shape⟩ := pairs_head c d rest
  have picked : pick (ctx,c::d::rest) = some ((c,d),rest) := by
    unfold pick
    rw [shape]
    apply List.find?_cons_of_pos
    change (tryPair (ctx,(c,d))).isSome = true
    rw [chosen]
    rfl
  simp [step,picked,chosen]

private theorem iterate_absorbs (ctx : Context) (c : Clause Nat) (rest : CNF Nat)
    (nested : ∀ d ∈ rest, containsDenial (ctx.1,(d,c)) = true) :
    (step ctx)^[rest.length + 1] (c::rest) = [c] := by
  induction rest with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,Function.iterate_succ_apply,step_absorbs (nested d List.mem_cons_self)]
    exact ih (fun e he => nested e (List.mem_cons_of_mem _ he))

theorem all_nested_to_one (n : Nat) : normalize ([],nested n) = [leader] := by
  apply iterate_absorbs
  intro d hd
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  apply (containsDenial_exact _ _ _).mpr
  intro a _ hr
  simpa [leader,Clause.eval_cons] using (Bool.or_eq_false_iff.mp (show
    (Literal.eval a (0,true) || Clause.eval a [(i+1,true)]) = false from hr)).1

theorem ten_regions : (nested 9).length = 10 ∧ AffineClauseVolume.solve ([],nested 9) = none := by
  decide +kernel

theorem ten_to_one : normalize ([],nested 9) = [leader] := all_nested_to_one 9

theorem decides_after_fusion : Cofactor.AffineHorn.solveWithFusion ([],nested 9) = some true := by
  unfold Cofactor.AffineHorn.solveWithFusion Cofactor.AffineHorn.recoverWithFusion
  rw [ten_regions.2]
  change (AffineClauseVolume.solve ([],normalize ([],nested 9))).elim
    (Cofactor.AffineHorn.solveWithLearning ([],nested 9)) some = some true
  rw [ten_to_one]
  decide +kernel

def split : Query := ([],[[(0,true),(1,true)],[(0,true),(1,false)]])

theorem creates_shorter_clause : normalize split = [leader] := by decide +kernel

def previouslyRefused : Cofactor.HornBlock.Query :=
  (AffineCertificate.rows (0,1,2,false) ++ [[(3,true),(4,true)],[(3,true),(4,true),(5,true)]],[0,1,2,3,4,5])

def mixedExtension : Query := ([⟨[0,1,2],false⟩],[[(3,true)],[(3,true),(4,true)]])

set_option maxHeartbeats 6000000 in
theorem extends_mixed_projector : Cofactor.AffineHorn.solveWithCoverage mixedExtension = none ∧
    Cofactor.AffineHorn.solveWithFusion mixedExtension = some true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem extends_cnf_projector : Cofactor.AffineHorn.evaluateCNFCovered (previouslyRefused,[]) = none ∧
    Cofactor.AffineHorn.evaluateCNFFused (previouslyRefused,[]) = some true := by decide +kernel

theorem merges_equal_on_affine_space :
    fuses (([⟨[0,1],false⟩],(leader,[(1,true)])),leader) = true := by decide +kernel

def crossing : Query := ([],[leader,[(1,true)]])

theorem crossing_not_fused : normalize crossing = crossing.2 := by decide +kernel

def triple : Query := ([⟨[0,1,2],false⟩],[[(0,true)],[(1,true)],[(2,true)]])

set_option maxHeartbeats 6000000 in
theorem triple_stalls : step (setup triple) triple.2 = triple.2 ∧ AffineClauseVolume.solve triple = none := by
  decide +kernel

theorem triple_covers : ¬ AffineClauseVolume.Satisfiable triple := by
  rintro ⟨a,ha,hc⟩
  have hb : AffineEquation.Holds ⟨[0,1,2],false⟩ a := ha _ List.mem_cons_self
  have bits : a 0 = true ∧ a 1 = true ∧ a 2 = true := by simpa [triple,Clause.eval_cons] using hc
  simp [AffineEquation.Holds,bits.1,bits.2.1,bits.2.2,Bool.add_eq_xor] at hb

end CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.decides_after_fusion
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.all_nested_to_one
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.extends_mixed_projector
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.extends_cnf_projector
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.creates_shorter_clause
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.crossing_not_fused
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.triple_stalls
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.Fixture.triple_covers
