import ResidualAffineHornCollective
import ResidualAffineFusionArity
import ResidualAffineDenialFusionFixture

namespace CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineFusionArity

def chain (n : Nat) : AffineDenialFusion.Query := (board n,clauses (List.range n))

theorem accepts_full_chain (n : Nat) : fuses (chain n,guard) = true := by
  have narrow : small (restricted (chain n,guard)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show c ∈ clauses (List.range n) from hc)
    let base := (restricted (chain n,guard)).1
    have forced : AffineWidthTwo.implies (base,AffineClauseLearning.pin (AffineClauseVolume.opposite (0,true))) = true :=
      (AffineWidthTwo.implies_exact _ _).mpr fun _ h => h _ List.mem_cons_self
    let alive : Literal Nat → Bool := fun l => !AffineWidthTwo.implies (base,AffineClauseLearning.pin (AffineClauseVolume.opposite l))
    have drop : alive (0,true) = false := by simp [alive,forced]
    change decide (([(0,true),(bit i,true)].filter alive).length ≤ 1) = true
    cases keep : alive (bit i,true) <;> simp [drop,keep]
  exact (fuses_exact_on_small narrow).mpr (fun _ h => global_fusion n h)

private theorem guard_in_pool {n : Nat} (positive : 0 < n) : guard ∈ AffineDenialFusion.pool (chain n) := by
  have rowMem : memberClause 0 ∈ (chain n).2 := List.mem_map_of_mem (List.mem_range.mpr positive)
  have here : 0 ∈ (chain n).2.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨memberClause 0,rowMem,true,List.mem_cons_self⟩)
  have label : 0 ∈ AffineDenialFusion.labels (chain n) := by
    unfold AffineDenialFusion.labels AffineClauseLearning.names
    exact List.mem_dedup.mpr (List.mem_append_right _ here)
  apply AffineDenialFusion.shorts_mem.mpr
  refine ⟨by decide,?_⟩
  intro l hl
  have same : l = (0,true) := List.mem_singleton.mp hl
  subst l
  exact List.mem_flatMap.mpr ⟨0,label,by simp⟩

private theorem chain_satisfiable {n : Nat} (positive : 0 < n) : AffineClauseVolume.Satisfiable (chain n) := by
  let a : Assignment := fun v => if v = 0 then true else witness 0 v
  have valid : (board n).Holds a := by
    intro e he
    have hh := witness_holds positive e he
    have scope : ∀ v ∈ e.vars, v ≠ 0 := by
      intro v hv
      simp only [board,List.mem_cons,List.mem_map] at he
      rcases he with rfl | rfl | ⟨i,_,rfl⟩
      · simp [state] at hv
        omega
      · simp [state] at hv
        omega
      · simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl <;> simp only [bit,state] <;> omega
    unfold AffineEquation.Holds at ⊢
    rw [List.map_congr_left (g := witness 0) (fun v hv => by simp [a,scope v hv])]
    exact hh
  exact ⟨a,valid,(clauses_true _ _).mpr (fun _ _ => Or.inl rfl)⟩

theorem decides_full_chain {n : Nat} (positive : 0 < n) : solve (chain n) = some true := by
  cases checked : findTarget (chain n) with
  | none =>
    have missed := List.find?_eq_none.mp checked guard (List.mem_append_right _ (guard_in_pool positive))
    exact False.elim (missed (accepts_full_chain n))
  | some t =>
    have shape : solve (chain n) = some (clauseSAT ((chain n).1,t)) := by simp [solve,checked]
    rw [shape,(solve_exact shape).mpr (chain_satisfiable positive)]

theorem resolves_ternary_fixed_point : solve AffineDenialFusion.Fixture.triple = some false := by decide +kernel

def source : Cofactor.HornBlock.Query :=
  (AffineCertificate.rows (1,2,3,false) ++ [[(0,true),(1,true)],[(0,true),(2,true)],[(0,true),(3,true)]],[0,1,2,3])

set_option maxHeartbeats 25000000 in
theorem source_extension : Cofactor.AffineHorn.evaluateCNFFused (source,[]) = none ∧
    Cofactor.AffineHorn.evaluateCNFCollective (source,[]) = some true := by decide +kernel

theorem visible_guard (b : Bool) : Cofactor.AffineHorn.evaluateCNFCollective
    ((source.1,[1,2,3]),if b then [0] else []) = some b := by
  cases b <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture.accepts_full_chain
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture.decides_full_chain
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture.resolves_ternary_fixed_point
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture.source_extension
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.Fixture.visible_guard
