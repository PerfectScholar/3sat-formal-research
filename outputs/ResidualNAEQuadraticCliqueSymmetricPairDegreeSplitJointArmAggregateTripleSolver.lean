import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedSolverNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleFusionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

local notation "tripleSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.solveAugmented

def cliqueTripleBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    tripleSolve (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_triple_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueTripleBankDecide bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : tripleSolve (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueTripleBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.solve_augmented_exact _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueTripleBankDecide,ps,good] at hit

def aggregateTripleBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueTripleBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_triple_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateTripleBankDecide bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueTripleBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_triple_bank_exact reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateTripleDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateTripleBankDecide bs r.1 else none

theorem aggregate_triple_exact {e : Energy} {b : Bool} (hit : aggregateTripleDecide e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateTripleBankDecide bs r.1=some b := by simpa [aggregateTripleDecide,r,bs,good] using hit
    exact (aggregate_triple_bank_exact both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateTripleDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_triple_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueTripleBankDecide p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.solve_augmented_poly.comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_triple_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateTripleBankDecide p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := clique_triple_bank_poly.comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_triple_poly : ComputableInPolyTime aggregateTripleDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := aggregate_triple_bank_poly.comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def tripleCombinedOracle (e : Energy) : Option Bool :=
  (aggregateTripleDecide e).orElse fun _=>weightedCombinedOracle e

theorem triple_combined_sound : AggregateOracleSound tripleCombinedOracle := by
  intro e b hit
  cases h : aggregateTripleDecide e with
  | none => exact weighted_combined_oracle_sound (show weightedCombinedOracle e=some b from by
      simpa [tripleCombinedOracle,h] using hit)
  | some c => exact aggregate_triple_exact (show aggregateTripleDecide e=some b from by
      simpa [tripleCombinedOracle,h] using hit)

theorem triple_combined_poly : ComputableInPolyTime tripleCombinedOracle E O :=
  Recover.FourBoundary.or_else_poly aggregate_triple_poly weighted_combined_oracle_poly

def tripleUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide tripleCombinedOracle e).orElse fun _=>weightedUnifiedDecide e

theorem triple_unified_exact {e : Energy} {b : Bool} (hit : tripleUnifiedDecide e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide tripleCombinedOracle e with
  | none => exact weighted_unified_decide_exact (show weightedUnifiedDecide e=some b from by
      simpa [tripleUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide tripleCombinedOracle e=some b := by
      simpa [tripleUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=tripleCombinedOracle) triple_combined_sound answer

theorem triple_unified_poly : ComputableInPolyTime tripleUnifiedDecide E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly triple_combined_poly) weighted_unified_decide_poly

theorem triple_unified_preserves_weighted {e : Energy} {b : Bool} (old : weightedUnifiedDecide e=some b) :
    tripleUnifiedDecide e=some b := by
  cases h : aggregateOracleDecide tripleCombinedOracle e with
  | none => simp [tripleUnifiedDecide,h,old]
  | some c =>
    have found : tripleUnifiedDecide e=some c := by simp [tripleUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((triple_unified_exact found).trans (weighted_unified_decide_exact old).symm)
    simpa [eq] using found

def tripleControlBank : CliqueBank :=
  [([0,1,2],1),([1,3],2),([0,2,3],1),([0,4],2),([1,2,4],1)]

theorem triple_bank_control :
    cliqueWeightedBankDecide tripleControlBank (cliqueBankFloor tripleControlBank)=none ∧
    cliqueTripleBankDecide tripleControlBank (cliqueBankFloor tripleControlBank)=some true := by decide +kernel

theorem P_eq_NP_of_triple_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,tripleUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(tripleUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput triple_unified_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using triple_unified_exact hit

#print axioms clique_triple_bank_exact
#print axioms aggregate_triple_exact
#print axioms clique_triple_bank_poly
#print axioms aggregate_triple_poly
#print axioms triple_unified_exact
#print axioms triple_unified_poly
#print axioms triple_unified_preserves_weighted
#print axioms triple_bank_control
#print axioms P_eq_NP_of_triple_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

