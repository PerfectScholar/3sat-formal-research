import ResidualMandatoryAffineRegions
import ResidualMandatorySupportRegionsControls
import ResidualAffineScopedShortening
import ResidualAffineAbsorptionBarrier

namespace CanonicalResidual.AffineClauseBatch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open SeedAutarky.OmissionGraph

set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

theorem gate_union_decided (gs : List AffineCertificate.Gate) :
    solve (gs.flatMap AffineCertificate.rows) = some (XORSAT.solve (gs.map AffineCertificate.equation)) := by
  let f : CNF Nat := gs.flatMap AffineCertificate.rows
  have covered (a : Nat → Bool) (h : (Neighbourhood.MixedAffine.equations f).Holds a) : f.eval a = true :=
    (AffineSharedElimination.extract_gate_union gs a).mp
      (fun e he => h e (List.mem_append_left _ he))
  have gatewise (a : Nat → Bool) : AffineSystem.Holds (gs.map AffineCertificate.equation) a ↔ f.eval a = true := by
    constructor
    · intro laws
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨g,hg,row⟩ := List.mem_flatMap.mp hr
      exact (CNF.eval_eq_true_iff ..).mp
        ((AffineCertificate.rows_equation a g).mpr (laws _ (List.mem_map_of_mem hg))) r row
    · intro full e he
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
      exact (AffineCertificate.rows_equation a g).mp ((CNF.eval_eq_true_iff ..).mpr
        (fun r rIn => (CNF.eval_eq_true_iff ..).mp full r (List.mem_flatMap.mpr ⟨g,hg,rIn⟩)))
  cases result : XORSAT.solve (gs.map AffineCertificate.equation)
  · have no : ¬ XORSAT.Satisfiable (body f).2.1 := by
      rintro ⟨a,core⟩
      have fSat := covered a (by simpa only [body_trim] using core)
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(gatewise a).mpr fSat⟩
      rw [result] at yes
      contradiction
    have dead : (body f).1 = false :=
      Bool.eq_false_iff.mpr (fun h => no ((body_live f).mp h))
    change solve f = some false
    simp [solve,verdict,dead]
  · obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp result
    exact solve_of_cover ⟨a,(gatewise a).mp model⟩ covered

theorem same_graph_answers :
    Regions.Affine.process (Regions.paritySquare false) = some true ∧
    Regions.Affine.process (Regions.paritySquare true) = some false := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def bridge : Row := [(0,false),(1,true)]

def cross (b : Bool) : CNF Nat := AffineSharedElimination.Examples.source b ++ [bridge]

theorem cross_same_support :
    (cross false).map (List.map Prod.fst) = (cross true).map (List.map Prod.fst) := rfl

theorem cross_old_keeps :
    bridge ∈ (AffineScopedShortening.prepare (cross false)).2.2 ∧
      bridge ∈ (AffineScopedShortening.prepare (cross true)).2.2 := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem cross_batch_residue :
    (body (cross false)).2.2 = [] ∧ (body (cross true)).2.2 = [bridge] := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def outside : CNF Nat := [[(4,true),(5,true),(6,true)],[(4,false),(5,false),(6,false)]]

def tether : Row := [(4,true),(0,false),(1,true)]

def attached : CNF Nat :=
  outside ++ AffineCertificate.rows (2,0,3,false) ++ AffineCertificate.rows (2,1,3,false) ++ [tether]

theorem local_parity_gain :
    solve attached = none ∧ Regions.erase attached = attached ∧ Regions.Affine.erase attached = outside := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem projected_fixed_distinct_support {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) :
    projectedBody (f,[]) = ([],f) := by
  rw [projectedBody_eq,AffineAbsorption.reduce_fixed_distinct_support shape]

def FixedSAT : Set (CNF Nat) := {f | projectedBody (f,[]) = ([],f) ∧ f ∈ ThreeSAT}

theorem fixed_sat_npHard : NPHard encCNF FixedSAT := by
  have same : FixedSAT = AffineAbsorption.FixedSAT := by
    ext f
    simp [FixedSAT,AffineAbsorption.FixedSAT,projectedBody_eq]
  rw [same]
  exact AffineAbsorption.fixed_sat_npHard

end CanonicalResidual.AffineClauseBatch
