import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev F := encPair (encList N) I
private abbrev Fs := encList F
private abbrev Pj := encCliqueProjection
private abbrev Ps := encCliqueProjectionBank
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W

theorem clique_projection_penalty_poly : ComputableInPolyTime cliqueProjectionPenalty Pj I := by
  refine (intBin_mul' (const 4) clique_wide_weight_poly).of_enc_eq ?_
  intro p
  by_cases h : p.1.length=p.2.1+2
  · simp [cliqueProjectionPenalty,cliqueWideWeight,h]
  · norm_num [cliqueProjectionPenalty,cliqueWideWeight,h,←mul_assoc]

theorem clique_weighted_bank_poly : ComputableInPolyTime cliqueWeightedBank Ps Ws :=
  map (clique_wide_literals_poly.prod clique_projection_penalty_poly)

attribute [local irreducible] cliqueWeightedBank cliqueBankValid cliqueBankFloor cliqueProjectBank
  cliqueSmallGapBankCheck CanonicalResidual.NAE.LowOccurrence.Weighted.solve

theorem clique_weighted_bank_decide_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueWeightedBankDecide p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let floor := clique_bank_floor_poly.comp bs
  let valid := clique_bank_valid_poly.comp bs
  let good := clique_small_gap_bank_check_poly.comp ps
  let target := intBin_mul' (const 2) (intBin_sub' t floor)
  let result := CanonicalResidual.NAE.LowOccurrence.Weighted.solve_poly.comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' valid good).ite result (const none)

attribute [local irreducible] cliqueWeightedBankDecide cliquePeelRunWith

theorem aggregate_weighted_bank_decide_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateWeightedBankDecide p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let bs := original.fst'
  let t := original.snd'
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_weighted_bank_decide_poly.comp (rs.prod target)
  let run := clique_peel_run_with_poly clique_sharp_can_peel_poly
  exact solve.comp ((id' (encIn:=X)).prod (run.comp (fst Fs I)))

attribute [local irreducible] aggregateWeightedBankDecide cliqueBankCheck discoverCliqueBank

theorem aggregate_weighted_decide_poly : ComputableInPolyTime aggregateWeightedDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := aggregate_weighted_bank_decide_poly.comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def weightedCombinedOracle (e : Energy) : Option Bool :=
  (aggregateWeightedDecide e).orElse fun _=>floorCombinedOracle e

theorem weighted_combined_oracle_sound : AggregateOracleSound weightedCombinedOracle := by
  intro e b hit
  cases h : aggregateWeightedDecide e with
  | some c =>
    have yes : aggregateWeightedDecide e=some b := by simpa [weightedCombinedOracle,h] using hit
    exact aggregate_weighted_decide_exact yes
  | none =>
    have yes : floorCombinedOracle e=some b := by simpa [weightedCombinedOracle,h] using hit
    exact floor_combined_oracle_sound yes

theorem weighted_combined_oracle_poly : ComputableInPolyTime weightedCombinedOracle E O :=
  Recover.FourBoundary.or_else_poly aggregate_weighted_decide_poly floor_combined_oracle_poly

def weightedUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide weightedCombinedOracle e).orElse fun _=>floorUnifiedDecide e

theorem weighted_unified_decide_exact {e : Energy} {b : Bool} (hit : weightedUnifiedDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateOracleDecide weightedCombinedOracle e with
  | some c =>
    have yes : aggregateOracleDecide weightedCombinedOracle e=some b := by simpa [weightedUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=weightedCombinedOracle) weighted_combined_oracle_sound yes
  | none => exact floor_unified_decide_exact (show floorUnifiedDecide e=some b from by
      simpa [weightedUnifiedDecide,h] using hit)

theorem weighted_unified_decide_poly : ComputableInPolyTime weightedUnifiedDecide E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly weighted_combined_oracle_poly) floor_unified_decide_poly

theorem weighted_unified_preserves_floor {e : Energy} {b : Bool} (old : floorUnifiedDecide e=some b) :
    weightedUnifiedDecide e=some b := by
  cases h : aggregateOracleDecide weightedCombinedOracle e with
  | none => simp [weightedUnifiedDecide,h,old]
  | some c =>
    have found : weightedUnifiedDecide e=some c := by simp [weightedUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((weighted_unified_decide_exact found).trans (floor_unified_decide_exact old).symm)
    simpa [eq] using found

theorem weighted_unified_accepts_new {e : Energy} {b : Bool} (hit : aggregateWeightedDecide e=some b) :
    weightedUnifiedDecide e=some b := by
  have newHit : weightedCombinedOracle e=some b := by simp [weightedCombinedOracle,hit]
  have yes : aggregateOracleDecide weightedCombinedOracle e=some b := aggregate_oracle_preserves_new newHit
  simp [weightedUnifiedDecide,yes]

theorem P_eq_NP_of_weighted_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,weightedUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(weightedUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput weighted_unified_decide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using weighted_unified_decide_exact hit

#print axioms clique_projection_penalty_poly
#print axioms clique_weighted_bank_poly
#print axioms clique_weighted_bank_decide_poly
#print axioms aggregate_weighted_decide_poly
#print axioms weighted_unified_decide_exact
#print axioms weighted_unified_decide_poly
#print axioms weighted_unified_preserves_floor
#print axioms weighted_unified_accepts_new
#print axioms P_eq_NP_of_weighted_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

