import ResidualAffineSignalDependenceNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactorNative

/-! Factor the constraints on the signal labels only after adjoining the
binary clauses. Signals from a shared underlying variable can still lie in
independent components. A crossing binary clause joins those components. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FreeProjection (Formula)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor
  (scopes pieces pieces_sat pieces_poly collect collect_true collect_false collect_poly ask ask_exact ask_decides_of_pivot)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split
  (narrowAnswer narrow_recognizes)

set_option maxRecDepth 6200
set_option maxHeartbeats 2100000

def jointPieces (f : Formula) : List Mixed := pieces (compile f)

theorem joint_exact (f : Formula) :
    (∀ p ∈ jointPieces f,Satisfiable p) ↔ ∃ a,f.eval (value a) = true :=
  (pieces_sat (compile f)).symm.trans (compile_exact f)

def solveJoint (rank cap held width : Nat) (f : Formula) : Option Bool :=
  collect rank cap held width (jointPieces f)

theorem solveJoint_exact {rank cap held width : Nat} {f : Formula} {b : Bool}
    (hit : solveJoint rank cap held width f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true := by
  cases b
  · obtain ⟨p,hp,answer⟩ := (collect_false ..).mp hit
    exact iff_of_false (by decide) (fun yes =>
      Bool.false_ne_true ((ask_exact answer).mpr ((joint_exact f).mpr yes p hp)))
  · exact iff_of_true rfl ((joint_exact f).mp fun p hp =>
      (ask_exact ((collect_true ..).mp hit p hp)).mp rfl)

def Ready (q : Mixed) : Prop :=
  (∀ r ∈ q.2,r.length ≤ 2) ∧
    ((∀ e ∈ q.1,e.vars.length ≤ 2) ∨ ∃ v ∈ XORSAT.labels q.1,
      ∀ e ∈ q.1,e.vars.length ≤ 2 ∨ (e.vars.length ≤ 3 ∧ v ∈ e.vars))

private theorem ask_ready {q : Mixed} (ready : Ready q) (rank cap held width : Nat) :
    ∃ b,ask rank cap held width q = some b := by
  obtain ⟨binary,thin | ⟨v,hv,pivot⟩⟩ := ready
  · obtain ⟨b,done⟩ := Option.isSome_iff_exists.mp ((narrow_recognizes q).mpr ⟨thin,binary⟩)
    exact ⟨b,by simp [ask,done]⟩
  · exact ask_decides_of_pivot binary hv pivot

theorem solveJoint_total (rank cap held width : Nat) (f : Formula)
    (readyParts : ∀ q ∈ jointPieces f,Ready q) : ∃ b,solveJoint rank cap held width f = some b := by
  classical
  by_cases existsBad : ∃ q ∈ jointPieces f,ask rank cap held width q = some false
  · exact ⟨false,(collect_false ..).mpr existsBad⟩
  · refine ⟨true,(collect_true ..).mpr fun q hq => ?_⟩
    obtain ⟨b,answer⟩ := ask_ready (readyParts q hq) rank cap held width
    cases b
    · exact (existsBad ⟨q,hq,answer⟩).elim
    · exact answer

theorem jointPieces_poly : ComputableInPolyTime jointPieces
    (encCNFOver (encList encNat)) (encList (encPair XORSAT.encoding encCNF)) :=
  pieces_poly.comp compile_poly

theorem solveJoint_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveJoint rank cap held width) (encCNFOver (encList encNat)) (encOption encBool) :=
  (collect_poly rank cap held width).comp jointPieces_poly

namespace Controls

private def bothTriangles : Formula :=
  [[([0,1],true),([0,1],false)],[([1,2],true),([1,2],false)],[([0,2],true),([0,2],false)],
   [([0,3],true),([0,3],false)],[([3,4],true),([3,4],false)],[([0,4],true),([0,4],false)]]

def sample (crosses : Bool) : Formula :=
  bothTriangles ++ [[([0,1],true),((if crosses then [0,3] else [0,2]),true)]] ++ bothTriangles

theorem same_affine_relation : (compile (sample false)).1 = (compile (sample true)).1 := by
  decide +kernel

theorem no_free_coordinates (crosses : Bool) :
    (retained (FreeProjection.supports (FreeProjection.normalize (sample crosses)))).length = 6 := by
  cases crosses <;> decide +kernel

theorem separated_scopes : (scopes (compile (sample false))).length = 2 := by decide +kernel

theorem coupled_scopes : (scopes (compile (sample true))).length = 1 := by decide +kernel

theorem separated_ready : ∀ q ∈ jointPieces (sample false), Ready q := by
  unfold Ready
  decide +kernel

theorem separated_decided (rank cap held width : Nat) :
    ∃ b,solveJoint rank cap held width (sample false) = some b :=
  solveJoint_total rank cap held width _ separated_ready

theorem coupled_no_single_pivot : ¬ ∀ q ∈ jointPieces (sample true), Ready q := by
  unfold Ready
  decide +kernel

private def boundaryBits (a b : Bool) : Nat → Bool := fun v =>
  if v = 1 then a else if v = 3 then b else false

theorem cross_reads (a b : Bool) :
    (sample true).eval (value (boundaryBits a b)) = (a || b) := by
  cases a <;> cases b <;> decide +kernel

theorem local_reads (a b : Bool) :
    (sample false).eval (value (boundaryBits a b)) = a := by
  cases a <;> cases b <;> decide +kernel

end Controls

end CanonicalResidual.AffineSignalProjection.Dependence
