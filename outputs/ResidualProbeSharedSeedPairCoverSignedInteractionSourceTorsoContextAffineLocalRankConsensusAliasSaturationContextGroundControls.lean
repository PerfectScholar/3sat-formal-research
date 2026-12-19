import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGround
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

/-! A joint pin can separate two genuinely ternary regions. A missing return implication keeps them joined. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def gates : List AffineCertificate.Gate :=
  [(1,2,0,false),(0,5,8,false),(8,6,7,true),(0,10,13,false),(13,11,12,true)]

def exterior (paired : Bool) : CNF Nat :=
  [[(1,false),(3,true)],[(1,true),(3,false)],[(2,false),(3,true)],
   if paired then [(2,true),(3,false)] else [(2,false),(3,true)],
   [(0,true),(4,true)],[(5,true),(9,true)],[(10,true),(14,true)]]

def choices (a b c : Nat) : CNF Nat :=
  [[(a,false),(b,false)],[(a,false),(c,false)],[(b,false),(c,false)]]

def frame (paired : Bool) : CNF Nat := exterior paired ++ choices 5 6 7 ++ choices 10 11 12
def formula (paired : Bool) : CNF Nat := AffineScopedImage.reify gates (frame paired)
def decoded (paired : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame paired)

def projectedBoard : XORSAT.System := (LocalRank.project (decoded true) []).1
def projected (paired : Bool) : Mixed := (projectedBoard,frame paired)

private theorem binary_frame (paired : Bool) : ProjectedPins.Binary (frame paired) := by
  have check : (frame paired).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases paired <;> decide +kernel
  exact fun r h => of_decide_eq_true (List.all_eq_true.mp check r h)

theorem input_width (paired : Bool) : ∀ r ∈ formula paired, r.length ≤ 3 := by
  have check : (formula paired).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases paired <;> decide +kernel
  exact fun r h => of_decide_eq_true (List.all_eq_true.mp check r h)

private theorem decoded_raw (paired : Bool) : Raw.decode (formula paired) = decoded paired :=
  Raw.decode_reify _ _ (binary_frame paired)

private theorem project_shape (paired : Bool) : LocalRank.project (decoded paired) [] = projected paired := by
  cases paired <;> apply beq_iff_eq.mp <;> decide +kernel

def old (paired : Bool) : Mixed := ContextComponent.compress (Raw.decode (formula paired))
def grounded (paired : Bool) : Mixed := rewrite (projected paired) (if paired then [(0,false)] else [])

def labelsBefore : Names := ((layout (projected true)).1.headD [])
def positiveWord : Names := [4,5,8,9,10,13,14]
def directionalWord : Names := [0,1,3,4,8,9,13,14]

theorem raw_satisfiable (paired : Bool) : (formula paired).Satisfiable := by
  cases paired
  · exact ⟨directionalWord.contains,by decide +kernel⟩
  · exact ⟨positiveWord.contains,by decide +kernel⟩

theorem exterior_does_not_pin_pivot (paired : Bool) :
    ∃ a : Nat → Bool, (frame paired).eval a = true ∧ a 0 = true := by
  let a : Names := [0,4,9,14]
  cases paired <;> exact ⟨a.contains,by decide +revert +kernel,by decide +revert +kernel⟩

theorem plan_pair : plan (projected true) = [(0,false)] ∧ plan (projected false) = [] := by
  constructor <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem prepared (paired : Bool) : prepare (Raw.decode (formula paired)) = grounded paired := by
  rw [decoded_raw,prepare,project_shape,ground]
  cases paired
  · rw [plan_pair.2]
    rfl
  · rw [plan_pair.1]
    rfl

private theorem old_same (paired : Bool) : old paired = projected paired := by
  rw [old,decoded_raw,ContextComponent.compress,project_shape]
  cases paired <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem exterior_old (paired : Bool) :
    layout (projected paired) = ([labelsBefore],exterior paired) := by
  cases paired <;> apply beq_iff_eq.mp <;> decide +kernel

theorem splits_genuine_regions :
    (layout (projected true)).1.length = 1 ∧ (layout (grounded true)).1.length = 3 ∧
    (layout (grounded false)).1.length = 1 ∧
    ((grounded true).1.filter fun e => e.vars.length == 3).length = 2 := by decide +kernel

private def outerWords : List Names :=
  [[4,9,14],[0,4,9,14],[1,2,3,4,9,14],[0,1,2,3,4,9,14],
   [4,5,9,14],[0,4,5,9,14],[1,2,3,4,5,9,14],[0,1,2,3,4,5,9,14]]

private def oldPorts := boundary (exterior true).distinctVars labelsBefore

private theorem enough_old (paired : Bool) :
    4 < (ProjectedPins.projection (exterior paired) (boundary (exterior paired).distinctVars labelsBefore)).length := by
  have ports : boundary (exterior paired).distinctVars labelsBefore = oldPorts := by
    cases paired <;> apply beq_iff_eq.mp <;> decide +kernel
  rw [ports]
  have thin : ProjectedPins.Binary (exterior paired) := fun r used => binary_frame paired r
    (List.mem_append_left _ (List.mem_append_left _ used))
  let stamps := outerWords.map (fun a => stamp oldPorts a.contains)
  have spread : stamps.Nodup := by decide +revert +kernel
  have models : outerWords.all (fun a => (exterior paired).eval a.contains) = true := by
    cases paired <;> decide +kernel
  have included : stamps ⊆ ProjectedPins.projection (exterior paired) oldPorts := by
    intro report used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    exact (ProjectedPins.projection_exact thin _ _).mpr ⟨a.contains,List.all_eq_true.mp models a ha,rfl⟩
  have prior := spread.length_le_of_subset included
  have size : stamps.length = 8 := rfl
  omega

private theorem projected_declines (paired : Bool) (rank held width : Nat) :
    Saturation.attempt rank 4 held width (projected paired) = none := by
  have trial : Satisfiable (projected paired) := by
    rw [←project_shape,←decoded_raw]
    exact (BeforePhases.project_sat _ []).mpr ((Raw.decode_sat _).mpr (raw_satisfiable paired))
  obtain ⟨a,holds,_⟩ := trial
  have site : labelsBefore ∈ (layout (projected paired)).1 := by simp [exterior_old]
  have large : 4 < (ProjectedPins.projection (layout (projected paired)).2
      (boundary (layout (projected paired)).2.distinctVars labelsBefore)).length := by
    rw [exterior_old]
    exact enough_old paired
  rw [Saturation.attempt,ComponentBinary.collect_none_of_large_projection
    (binary_frame paired) ⟨a,holds⟩ site large,Option.bind_none]

theorem context_declines (paired : Bool) (rank held width : Nat) :
    ContextComponent.attempt rank 4 held width (formula paired) = none := by
  change Saturation.attempt rank 4 held width (old paired) = none
  rw [old_same]
  exact projected_declines paired rank held width

theorem directional_declines (rank held width : Nat) :
    ContextGround.attempt rank 4 held width (formula false) = none := by
  have shape : grounded false = projected false := by apply beq_iff_eq.mp; decide +kernel
  change Saturation.attempt rank 4 held width (prepare (Raw.decode (formula false))) = none
  rw [prepared,shape]
  exact projected_declines false rank held width

theorem grounded_accepts (held width : Nat) :
    ContextGround.attempt 1 4 held width (formula true) = some true := by
  have thin : ProjectedPins.Binary (grounded true).2 := rewrite_binary (binary_frame true) _
  have ranks : (layout (grounded true)).1.all
      (fun b => Decidable.decide ((piece (grounded true) b).1.length ≤ 1)) = true := by decide +kernel
  have ports : (layout (grounded true)).1.all
      (fun b => Decidable.decide ((boundary (layout (grounded true)).2.distinctVars b).length ≤ 2)) = true :=
    by decide +kernel
  obtain ⟨answer,early⟩ := LocalRank.attempt_of_two_ports (k := 1) (cap := 4) thin (by decide)
    (fun b used => of_decide_eq_true (List.all_eq_true.mp ranks b used))
    (fun b used => of_decide_eq_true (List.all_eq_true.mp ports b used))
  have complete := Saturation.attempt_retains (Alias.attempt_retains (Closure.attempt_retains
    (Consensus.attempt_retains (Tables.attempt_retains (held := held) (width := width) early))))
  have verdict : ContextGround.attempt 1 4 held width (formula true) = some answer := by
    simpa only [ContextGround.attempt,ContextGround.attemptMixed,prepared] using complete
  exact verdict.trans (congrArg some ((ContextGround.attempt_exact verdict).mpr (raw_satisfiable true)))

theorem paired_combined_accepts (held width : Nat) :
    ContextGround.solveCNF 1 4 held width (formula true) = some true := by
  simp only [ContextGround.solveCNF,grounded_accepts,Option.orElse_some]

theorem matched_joint_pin (held width : Nat) :
    ContextComponent.attempt 1 4 held width (formula true) = none ∧
      ContextGround.attempt 1 4 held width (formula true) = some true ∧
      ContextGround.attempt 1 4 held width (formula false) = none ∧
      (formula false).Satisfiable :=
  ⟨context_declines true 1 held width,grounded_accepts held width,
    directional_declines 1 held width,raw_satisfiable false⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Control
