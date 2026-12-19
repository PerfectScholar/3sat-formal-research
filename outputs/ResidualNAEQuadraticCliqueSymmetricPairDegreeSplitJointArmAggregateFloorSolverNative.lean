import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateFloorSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.LowDegreeSolver
  (solveLow solve_low_exact solve_low_poly)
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
private abbrev Ps := encCliqueProjectionBank

theorem clique_projection_positive_poly : ComputableInPolyTime cliqueProjectionPositive Ps encCNF :=
  map clique_wide_literals_poly

attribute [local irreducible] cliqueProjectionPositive cliqueBankValid cliqueBankFloor cliqueProjectBank
  cliqueSmallGapBankCheck solveLow

theorem clique_floor_bank_decide_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueFloorBankDecide p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let floor := clique_bank_floor_poly.comp bs
  let valid := clique_bank_valid_poly.comp bs
  let below := intBin_lt' t floor
  let equal := beq t floor
  let good := clique_small_gap_bank_check_poly.comp ps
  let lowSolver := solve_low_poly.comp (clique_projection_positive_poly.comp ps)
  let negative := equal.ite (const (encOut:=O) (some false)) (const none)
  let result := (snd X B).ite (const (encOut:=O) (some true)) (negative.comp (fst X B))
  have adapt : ComputableInPolyTime (fun p : (CliqueBank×Int)×Bool=>
      if p.2 then some true else if p.1.2=cliqueBankFloor p.1.1 then some false else none)
      (encPair X B) O := by
    refine result.of_enc_eq ?_
    intro p
    cases p.2 <;> by_cases h : p.1.2=cliqueBankFloor p.1.1 <;> simp [h,Function.comp_apply]
  let finished := optionElimWithInput
    (body:=fun (p : CliqueBank×Int) b=>if b then some true else if p.2=cliqueBankFloor p.1 then some false else none)
    lowSolver (const (encOut:=O) none) adapt
  let checked := good.ite finished (const none)
  let proceed := below.ite (const (some false)) checked
  refine (valid.ite proceed (const none)).of_enc_eq ?_
  intro p
  by_cases v : cliqueBankValid p.1=true
  · by_cases low : p.2<cliqueBankFloor p.1
    · simp [cliqueFloorBankDecide,v,low,Function.comp_apply]
    · by_cases good : cliqueSmallGapBankCheck (cliqueProjectBank p.1)=true
      · cases h : solveLow (cliqueProjectionPositive (cliqueProjectBank p.1)) with
        | none => simp [cliqueFloorBankDecide,v,low,good,h,Function.comp_apply]
        | some b => cases b <;> simp [cliqueFloorBankDecide,v,low,good,h,Function.comp_apply]
      · simp [cliqueFloorBankDecide,v,low,good,Function.comp_apply]
  · simp [cliqueFloorBankDecide,v,Function.comp_apply]

attribute [local irreducible] cliqueFloorBankDecide cliquePeelRunWith

theorem aggregate_floor_bank_decide_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateFloorBankDecide p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let bs := original.fst'
  let t := original.snd'
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_floor_bank_decide_poly.comp (rs.prod target)
  let run := clique_peel_run_with_poly clique_sharp_can_peel_poly
  exact solve.comp ((id' (encIn:=X)).prod (run.comp (fst Fs I)))

attribute [local irreducible] aggregateFloorBankDecide cliqueBankCheck discoverCliqueBank

theorem aggregate_floor_decide_poly : ComputableInPolyTime aggregateFloorDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := aggregate_floor_bank_decide_poly.comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def floorCombinedOracle (e : Energy) : Option Bool :=
  (aggregateFloorDecide e).orElse fun _=>wideCombinedOracle e

theorem floor_combined_oracle_sound : AggregateOracleSound floorCombinedOracle := by
  intro e b hit
  cases h : aggregateFloorDecide e with
  | some c =>
    have yes : aggregateFloorDecide e=some b := by simpa [floorCombinedOracle,h] using hit
    exact aggregate_floor_decide_exact yes
  | none =>
    have yes : wideCombinedOracle e=some b := by simpa [floorCombinedOracle,h] using hit
    exact wide_combined_oracle_sound yes

theorem floor_combined_oracle_poly : ComputableInPolyTime floorCombinedOracle E O :=
  Recover.FourBoundary.or_else_poly aggregate_floor_decide_poly wide_combined_oracle_poly

def floorUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide floorCombinedOracle e).orElse fun _=>wideUnifiedDecide e

theorem floor_unified_decide_exact {e : Energy} {b : Bool} (hit : floorUnifiedDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateOracleDecide floorCombinedOracle e with
  | some c =>
    have yes : aggregateOracleDecide floorCombinedOracle e=some b := by simpa [floorUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=floorCombinedOracle) floor_combined_oracle_sound yes
  | none => exact wide_unified_decide_exact (show wideUnifiedDecide e=some b from by
      simpa [floorUnifiedDecide,h] using hit)

theorem floor_unified_decide_poly : ComputableInPolyTime floorUnifiedDecide E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly floor_combined_oracle_poly) wideUnifiedDecide_poly

theorem floor_unified_preserves_wide {e : Energy} {b : Bool} (old : wideUnifiedDecide e=some b) :
    floorUnifiedDecide e=some b := by
  cases h : aggregateOracleDecide floorCombinedOracle e with
  | none => simp [floorUnifiedDecide,h,old]
  | some c =>
    have found : floorUnifiedDecide e=some c := by simp [floorUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((floor_unified_decide_exact found).trans (wide_unified_decide_exact old).symm)
    simpa [eq] using found

theorem P_eq_NP_of_floor_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,floorUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(floorUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput floor_unified_decide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using floor_unified_decide_exact hit

#print axioms clique_projection_positive_poly
#print axioms clique_floor_bank_decide_poly
#print axioms aggregate_floor_decide_poly
#print axioms floor_unified_decide_exact
#print axioms floor_unified_decide_poly
#print axioms floor_unified_preserves_wide
#print axioms P_eq_NP_of_floor_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

