import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTables

/-! A completed report is determined by the projected extension relation and the binary exterior. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 400000
attribute [local irreducible] observe ProjectedPins.viable

theorem observe_accepts_filter {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {r : Report}
    (found : observe k cap base s ports = some r) :
    r.2.2 = r.2.1.filter (fun pins => phase k (prepare s ports) pins == some true) := by
  rw [(observe_data found).2.2.2]
  simp [positives,replies,List.filter_map,List.map_map,Function.comp_def]

theorem observe_congr {k₁ k₂ cap₁ cap₂ : Nat} {base : CNF Nat} {s₁ s₂ : Mixed}
    {ports : Names} {r₁ r₂ : Report}
    (thin : ProjectedPins.Binary base) (local₁ : ProjectedPins.Binary s₁.2)
    (local₂ : ProjectedPins.Binary s₂.2)
    (left : observe k₁ cap₁ base s₁ ports = some r₁)
    (right : observe k₂ cap₂ base s₂ ports = some r₂)
    (same : ∀ a, base.eval a = true → (Extends s₁ ports a ↔ Extends s₂ ports a)) :
    r₁ = r₂ := by
  have d₁ := observe_data left
  have d₂ := observe_data right
  have project₁ : r₁.2.1 = ProjectedPins.projection base ports := by
    rw [←d₁.1]
    exact (observe_ready left thin).1
  have project₂ : r₂.2.1 = ProjectedPins.projection base ports := by
    rw [←d₂.1]
    exact (observe_ready right thin).1
  have accepted : r₁.2.2 = r₂.2.2 := by
    rw [observe_accepts_filter left,observe_accepts_filter right,project₁,project₂]
    apply List.filter_congr
    intro pins used
    obtain ⟨a,exterior,shape⟩ := (ProjectedPins.projection_exact thin ports pins).mp used
    have leftUsed : pins ∈ r₁.2.1 := project₁.symm ▸ used
    have rightUsed : pins ∈ r₂.2.1 := project₂.symm ▸ used
    have check₁ := positives_iff (rankCap := k₁) (saved := prepare s₁ ports) leftUsed
    have check₂ := positives_iff (rankCap := k₂) (saved := prepare s₂ ports) rightUsed
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [←check₁,←check₂,←d₁.2.2.2,←d₂.2.2.2]
    change pins = stamp ports a at shape
    have law₁ : stamp ports a ∈ r₁.2.2 ↔ Extends s₁ ports a := by
      simpa only [d₁.1] using observe_exact left thin local₁ exterior
    have law₂ : stamp ports a ∈ r₂.2.2 ↔ Extends s₂ ports a := by
      simpa only [d₂.1] using observe_exact right thin local₂ exterior
    rw [shape,law₁,law₂]
    exact same a exterior
  exact Prod.ext (d₁.1.trans d₂.1.symm) (Prod.ext (project₁.trans project₂.symm) accepted)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
