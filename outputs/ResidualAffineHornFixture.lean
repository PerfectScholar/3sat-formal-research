import ResidualAffineHornNative
import ResidualAffineHornBarrier
import ResidualPhaseAffineViews
import ResidualHornBlockEmbeddingNative

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture

open Cslib.Logic.PL Cslib.Complexity

def formula : CNF Nat :=
  AffineCertificate.rows (0,1,2,false) ++ [[(0,false),(1,true)],[(0,true),(3,true)]]

def query : HornBlock.Query := (formula,[0,1])

theorem visible_drop :
    (Neighbourhood.AffineViews.transform (Neighbourhood.MixedAffine.fromCNF formula,[0])).isSome = true ∧
    (HornBlock.visibleNames (formula,[0])).length = 3 ∧ (HornBlock.visibleNames query).length = 2 := by
  decide +kernel

theorem affine_only_refuses :
    Neighbourhood.AffineViews.transform (Neighbourhood.MixedAffine.fromCNF formula,[0,1]) = none := by
  decide +kernel

theorem horn_only_refuses : HornBlock.evaluate (query,[2]) = none := by decide +kernel

def sample (y z : Bool) : List Nat := (if y then [2] else []) ++ (if z then [3] else [])

set_option maxHeartbeats 1500000 in
theorem joint_projects (y z : Bool) : evaluateCNF (query,sample y z) = some (!y || z) := by
  cases y <;> cases z <;> decide +kernel

theorem no_fixed_orientation (m : Assignment) :
    ¬ ((PolarityChange.formula m (linkRows [0,1] false)).IsHorn ∧
      (PolarityChange.formula m (linkRows [0,1] true)).IsHorn) := by
  rw [linkOrientation,linkOrientation]
  rintro ⟨a,b⟩
  rw [a] at b
  contradiction

theorem hiding_third_refuses : evaluateCNF ((formula,[0,1,2]),[]) = none := by decide +kernel

def source : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

def padded := HornBlock.Embedding.embed source

theorem padded_sat : padded.1.Satisfiable :=
  (HornBlock.Embedding.embed_satisfiable source).mpr ⟨(· == 0),by decide +kernel⟩

set_option maxHeartbeats 2500000 in
theorem padding_cannot_hide_visible : evaluateCNF ((padded.1,padded.1.distinctVars),[]) = none := by
  decide +kernel

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture.joint_projects
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture.visible_drop
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture.no_fixed_orientation
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.Fixture.padding_cannot_hide_visible
