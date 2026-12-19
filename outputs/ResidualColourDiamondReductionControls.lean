import ResidualColourDiamondReductionNative
import ResidualColourSquareParityControls

namespace CanonicalResidual.ColourApexFold.DiamondReduction.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.ColourApexFold.LayerWinding.Controls (five fiveOpen seven)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 13500000
set_option maxRecDepth 12000

def wrap (g : Graph) (e : Edge) (a : Nat) : Graph :=
  PairQuotient.normalize (g.1 ++ [a,a+1,a+2],
    (g.2.filter (· != e)) ++ [(e.1,a+1),(e.1,a+2),(a,a+1),(a,a+2),(a+1,a+2),(e.2,a)])

def sevenWrapped : Graph := wrap seven (0,1) 22
def fiveMiddle : Graph := wrap five (0,1) 29
def fiveWrapped : Graph := wrap (wrap five (24,25) 26) (0,1) 29
def openMiddle : Graph := wrap fiveOpen (0,1) 29
def openWrapped : Graph := wrap (wrap fiveOpen (24,25) 26) (0,1) 29

private theorem normalize_twice (g : Graph) :
    PairQuotient.normalize (PairQuotient.normalize g) = PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e used
  have members := PairQuotient.mem_pool.mp used
  exact PairQuotient.normalize_adjacent members.1 members.2.1

private theorem once {source final : Graph} (normal : PairQuotient.normalize source = source)
    (budget : 1 ≤ source.1.length) (first : DiamondReduction.step source = final)
    (stable : choice final = none) : run source = final :=
  run_of_round source final budget (by rw [normal,Function.iterate_one,first]) stable

private theorem twice {source mid final : Graph} (normal : PairQuotient.normalize source = source)
    (budget : 2 ≤ source.1.length) (first : DiamondReduction.step source = mid)
    (second : DiamondReduction.step mid = final) (stable : choice final = none) :
    run source = final := by
  apply run_of_round source final budget _ stable
  rw [normal]
  change DiamondReduction.step (DiamondReduction.step source) = final
  rw [first,second]

theorem seven_one_step : DiamondReduction.step sevenWrapped = seven := by
  apply beq_iff_eq.mp
  decide +kernel

theorem five_first_step : DiamondReduction.step fiveWrapped = fiveMiddle := by
  apply beq_iff_eq.mp
  decide +kernel

theorem five_second_step : DiamondReduction.step fiveMiddle = five := by
  apply beq_iff_eq.mp
  decide +kernel

theorem open_first_step : DiamondReduction.step openWrapped = openMiddle := by
  apply beq_iff_eq.mp
  decide +kernel

theorem open_second_step : DiamondReduction.step openMiddle = fiveOpen := by
  apply beq_iff_eq.mp
  decide +kernel

theorem seven_recovers : run sevenWrapped = seven :=
  once (normalize_twice _) (by decide +kernel) seven_one_step (by apply beq_iff_eq.mp; decide +kernel)

theorem five_recovers : run fiveWrapped = five :=
  twice (normalize_twice _) (by decide +kernel) five_first_step five_second_step
    (by apply beq_iff_eq.mp; decide +kernel)

theorem open_recovers : run openWrapped = fiveOpen :=
  twice (normalize_twice _) (by decide +kernel) open_first_step open_second_step
    (by apply beq_iff_eq.mp; decide +kernel)

private theorem parity_model {g : Graph} (trueNames : List Nat)
    (valid : (SquareParity.system g).all (fun e => (e.vars.map trueNames.contains).sum == e.rhs) = true) :
    XORSAT.Satisfiable (SquareParity.system g) := by
  refine ⟨trueNames.contains,fun e used => ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp valid e used)

private theorem parity_passes {g : Graph} (model : XORSAT.Satisfiable (SquareParity.system g)) :
    SquareParity.rejects g = false := by
  simp only [SquareParity.rejects,(XORSAT.solve_eq_true_iff _).mpr model,Bool.not_true]

theorem seven_prior_passes : SquareParity.rejects sevenWrapped = false :=
  parity_passes (parity_model [53,105] (by decide +kernel))

theorem five_prior_passes : SquareParity.rejects fiveWrapped = false :=
  parity_passes (parity_model [67] (by decide +kernel))

theorem open_stays_colourable : Colourable openWrapped 3 := by
  apply (run_exact _).mp
  rw [open_recovers]
  exact LayerWinding.Controls.five_open_colourable

theorem open_passes : rejects openWrapped = false :=
  Bool.eq_false_iff.mpr (fun rejected => rejects_sound rejected open_stays_colourable)

def sevenWrappedRaw : CNF Nat := ColourApexFold.Controls.graphRaw sevenWrapped
def fiveWrappedRaw : CNF Nat := ColourApexFold.Controls.graphRaw fiveWrapped

private theorem seven_read : readGraph (Raw.decode sevenWrappedRaw) = some sevenWrapped := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem five_read : readGraph (Raw.decode fiveWrappedRaw) = some fiveWrapped := by
  apply beq_iff_eq.mp
  decide +kernel

theorem seven_prior_attempt : SquareParity.attempt (Raw.decode sevenWrappedRaw) = none := by
  simp only [SquareParity.attempt,seven_read,seven_prior_passes,Bool.false_eq_true,ite_false]

theorem five_prior_attempt : SquareParity.attempt (Raw.decode fiveWrappedRaw) = none := by
  simp only [SquareParity.attempt,five_read,five_prior_passes,Bool.false_eq_true,ite_false]

theorem seven_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width sevenWrappedRaw = some false := by
  have now : rejects sevenWrapped = true := by
    simp only [rejects,refutes,seven_recovers,SquareParity.Controls.seven_rejects,Bool.or_true]
  simp only [solveCNF,attempt,seven_read,now,ite_true,Option.orElse_some]

theorem five_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width fiveWrappedRaw = some false := by
  have now : rejects fiveWrapped = true := by
    simp only [rejects,refutes,five_recovers,SquareParity.Controls.five_rejects,Bool.or_true]
  simp only [solveCNF,attempt,five_read,now,ite_true,Option.orElse_some]

def leaky : Graph := (List.range 6,
  [(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(2,4),(2,5)])

theorem leaky_rule_declined : inspect leaky (2,3) = none := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem literal_edges {a b c d : Fin 3}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  revert ab ac ad bc bd cd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem leaky_uncolourable : ¬ Colourable leaky 3 := by
  rintro ⟨model,fit⟩
  have link {u v : Nat} (hu : u < 6) (hv : v < 6) (edge : adjacent leaky u v = true) : model u ≠ model v :=
    fit u (List.mem_range.mpr hu) v (List.mem_range.mpr hv) edge
  exact literal_edges
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 0 2 = true))
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 0 4 = true))
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 0 5 = true))
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 2 4 = true))
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 2 5 = true))
    (link (by decide) (by decide) (by decide +kernel : adjacent leaky 4 5 = true))

theorem leaky_unchecked_reduction_colours : Colourable (reduce leaky ((0,1),(2,3))) 3 := by
  let f (v : Nat) : Fin 3 := if v = 4 then 1 else if v = 5 then 2 else 0
  have check : ((reduce leaky ((0,1),(2,3))).2.all (fun e => f e.1 != f e.2)) = true := by decide +kernel
  refine ⟨f,fun u _ v _ used => ?_⟩
  rcases adjacent_iff.mp used with direct | inverse
  · exact bne_iff_ne.mp (List.all_eq_true.mp check _ direct)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp check _ inverse)).symm

end CanonicalResidual.ColourApexFold.DiamondReduction.Controls
