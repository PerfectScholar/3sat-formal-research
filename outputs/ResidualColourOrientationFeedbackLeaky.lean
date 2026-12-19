import ResidualColourOrientationFeedbackNative
import ResidualColourOrientationFeedbackCertificates
import ResidualColourDiamondReductionControls

namespace CanonicalResidual.ColourApexFold.OrientationFeedback.Leaky

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.ColourApexFold.LayerWinding.Controls (seven)
open CanonicalResidual.ColourApexFold.DiamondReduction.Controls (sevenWrapped)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 13000000
set_option maxRecDepth 12000

def source : Graph :=
  let names := 0 :: 22 :: ((sevenWrapped.1 ++ [25]).filter fun v => v != 0 && v != 22)
  PairQuotient.normalize (names,sevenWrapped.2 ++ [(23,25)])

def equalOffer : Offer := (((0,22),23),true)
def reduced : Graph := replace source equalOffer
def raw : CNF Nat := ColourApexFold.Controls.graphRaw source

private theorem normalize_twice (g : Graph) :
    PairQuotient.normalize (PairQuotient.normalize g) = PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e used
  have members := PairQuotient.mem_pool.mp used
  exact PairQuotient.normalize_adjacent members.1 members.2.1

theorem source_declines_private : DiamondReduction.choice source = none := by
  apply beq_iff_eq.mp
  decide +kernel

theorem source_passes_squares : SquareParity.rejects source = false := by
  let bits (i : Nat) : Bool := ([55,109] : List Nat).contains i
  have certificate : (SquareParity.system source).all (fun e => (e.vars.map bits).sum == e.rhs) = true := by
    decide +kernel
  have model : XORSAT.Satisfiable (SquareParity.system source) :=
    ⟨bits,fun e used => beq_iff_eq.mp (List.all_eq_true.mp certificate e used)⟩
  simp only [SquareParity.rejects,(XORSAT.solve_eq_true_iff _).mpr model,Bool.not_true]

theorem learns_equal : select source (survey source).2 = some equalOffer := by
  apply first_forced (by apply beq_iff_eq.mp; decide +kernel)
  exact triangle_glue (g := source) (u := 0) (v := 22) (w := 23) (z := 24)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem reduced_contains_original :
    seven.1 ⊆ reduced.1 ∧ ∀ u v,adjacent seven u v = true → adjacent reduced u v = true := by
  have nodes : seven.1.all reduced.1.contains = true := by decide +kernel
  have links : seven.2.all (fun e => adjacent reduced e.1 e.2) = true := by decide +kernel
  refine ⟨fun v used => List.contains_iff_mem.mp (List.all_eq_true.mp nodes v used),?_⟩
  intro u v edge
  rcases adjacent_iff.mp edge with e | e
  · exact List.all_eq_true.mp links (u,v) e
  · exact (adjacent_symm reduced u v).trans (List.all_eq_true.mp links (v,u) e)

theorem reduced_rejects : SquareParity.rejects reduced = true :=
  inherited_square_failure reduced_contains_original.1 reduced_contains_original.2
    SquareParity.Controls.seven_rejects

theorem source_rejects : rejects source = true := by
  have none := run_from_one_forced source equalOffer (normalize_twice _) (by decide +kernel)
    learns_equal reduced_rejects
  simp [rejects,none]

private theorem recognized : readGraph (Raw.decode raw) = some source := by
  apply beq_iff_eq.mp
  decide +kernel

theorem previous_attempt_unresolved : DiamondReduction.attempt (Raw.decode raw) = none := by
  have noMove : DiamondReduction.step source = source := by simp [DiamondReduction.step,source_declines_private]
  have original : DiamondReduction.run source = source := by
    unfold DiamondReduction.run
    rw [show PairQuotient.normalize source = source from normalize_twice _,Function.iterate_fixed noMove]
  have loop : DiamondReduction.looped source = false := by decide +kernel
  simp only [DiamondReduction.attempt,recognized,DiamondReduction.rejects,original,
    DiamondReduction.refutes,loop,source_passes_squares,Bool.false_or,Bool.false_eq_true,ite_false]

theorem raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width raw = some false := by
  simp only [solveCNF,direct,recognized,source_rejects,ite_true,Option.orElse_some]

def opened : Graph := (source.1,source.2.filter (· != (14,21)))

theorem opened_colourable : Colourable opened 3 := by
  let table : List (Fin 3) := [0,2,1,0,1,0,1,0,2,1,0,1,0,1,0,2,1,2,1,2,1,0,0,1,2,0]
  let colour (v : Nat) : Fin 3 := table.getD v 0
  have cert : opened.2.all (fun e => colour e.1 != colour e.2) = true := by decide +kernel
  refine ⟨colour,fun u _ v _ edge => ?_⟩
  rcases adjacent_iff.mp edge with first | last
  · exact bne_iff_ne.mp (List.all_eq_true.mp cert (u,v) first)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp cert (v,u) last)).symm

theorem opened_survives : rejects opened = false :=
  Bool.eq_false_iff.mpr fun bad => rejects_sound bad opened_colourable

end CanonicalResidual.ColourApexFold.OrientationFeedback.Leaky
