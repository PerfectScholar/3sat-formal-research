import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationComponentBinary
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 450000
attribute [local irreducible] AffineWidthTwo.replace collect gather finish observe observeSite layout

private theorem narrow_names {f g : XORSAT.System} (found : AffineWidthTwo.replace f = some g)
    {e : AffineEquation Nat} (used : e ∈ g) : e.vars ⊆ XORSAT.labels f := by
  obtain ⟨rfl,_⟩ := (AffineWidthTwo.replace_spec f g).mp found
  obtain ⟨row,offered,test⟩ := List.mem_flatMap.mp (List.mem_filter.mp used).1
  have scope : e.vars = row := by
    simp only [AffineWidthTwo.alternatives,List.mem_cons,List.not_mem_nil,or_false] at test
    rcases test with rfl | rfl <;> rfl
  rw [scope]
  rcases List.mem_cons.mp offered with rfl | live
  · exact fun _ h => (List.not_mem_nil h).elim
  · rcases List.mem_append.mp live with single | pair
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp single
      exact fun x hx => (List.mem_singleton.mp hx).symm ▸ hv
    · obtain ⟨u,hu,listed⟩ := List.mem_flatMap.mp pair
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp listed
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      exact hx.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)

private theorem link_names {vs : List Nat} {rhs : Bool} {r : Clause Nat}
    (row : r ∈ Cofactor.AffineHorn.linkRows vs rhs) {l : Literal Nat} (use : l ∈ r) : l.1 ∈ vs := by
  rcases vs with _ | ⟨v,_ | ⟨u,_ | ⟨w,rest⟩⟩⟩
  · cases rhs <;> simp [Cofactor.AffineHorn.linkRows] at row
    subst r
    exact (List.not_mem_nil use).elim
  · simp [Cofactor.AffineHorn.linkRows] at row
    subst r
    obtain rfl := List.mem_singleton.mp use
    exact List.mem_cons_self
  · simp only [Cofactor.AffineHorn.linkRows,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at use ⊢ <;>
      rcases use with rfl | rfl <;> simp
  · simp [Cofactor.AffineHorn.linkRows] at row

theorem translate_names (f : XORSAT.System) : (translate f).2.vars ⊆ XORSAT.labels f := by
  unfold translate
  cases found : AffineWidthTwo.replace f with
  | none =>
    intro v seen
    simp [CNF.mem_vars] at seen
  | some g =>
    intro v live
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp live
    obtain ⟨e,used,listed⟩ := List.mem_flatMap.mp hr
    exact narrow_names found used (link_names listed hl)

theorem translate_of_representable {f : XORSAT.System}
    (representation : ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent f g) :
    (translate f).1 = [] := by
  obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp ((AffineWidthTwo.replace_complete f).mpr representation)
  simp only [translate,found,Option.elim_some]

theorem attempt_mixed_of_two_ports {s : Mixed} {rank cap held width : Nat}
    (thin : ProjectedPins.Binary s.2) (enough : 4 ≤ cap)
    (small : ∀ b ∈ (layout (compress s)).1, (piece (compress s) b).1.length ≤ rank)
    (ports : ∀ b ∈ (layout (compress s)).1,
      (boundary (layout (compress s)).2.distinctVars b).length ≤ 2) :
    ∃ answer, attemptMixed rank cap held width s = some answer := by
  obtain ⟨a,prior⟩ := LocalRank.attempt_of_two_ports (compress_binary thin) enough small ports
  exact ⟨a,Saturation.attempt_retains (Alias.attempt_retains (Closure.attempt_retains
    (Consensus.attempt_retains (Tables.attempt_retains prior))))⟩

theorem collect_none_of_large_projection {s : Mixed} {rank cap : Nat} {b : Names}
    (thin : ProjectedPins.Binary s.2) (live : XORSAT.Satisfiable s.1)
    (site : b ∈ (layout s).1)
    (large : cap < (ProjectedPins.projection (layout s).2
      (boundary (layout s).2.distinctVars b)).length) :
    collect rank cap s = none := by
  let out := layout s
  let ports := boundary out.2.distinctVars b
  have width : ProjectedPins.Binary out.2 := cross_width thin
  have exhausted : ProjectedPins.run (out.2,cap) ports = none := by
    rw [ProjectedPins.run_exact width,ProjectedPins.fit,ite_eq_right (Nat.not_le.mpr large)]
  have missing : observeSite rank cap s out.2 out.2.distinctVars b = none := by
    rw [observeSite,observe]
    change (ProjectedPins.run (out.2,cap) ports).bind _ = none
    rw [exhausted,Option.bind_none]
  have member : none ∈ gather rank cap s out := by
    rw [←missing,gather]
    exact List.mem_map_of_mem site
  have failed : (gather rank cap s out).all Option.isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    exact Bool.false_ne_true (List.all_eq_true.mp all none member)
  have clean : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (thin r hr))
  have possible : XORSAT.solve s.1 = true := (XORSAT.solve_eq_true_iff _).mpr live
  rw [collect,ite_eq_left clean,ite_eq_left possible]
  change finish out.2 (gather rank cap s out) = none
  rw [finish,failed,ite_eq_right Bool.false_ne_true]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary
