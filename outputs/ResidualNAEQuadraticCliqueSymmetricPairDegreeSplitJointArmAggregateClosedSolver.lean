import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateTripleSolver
import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

local notation "WeightedFormula" => CanonicalResidual.NAE.LowOccurrence.Weighted.WeightedFormula
local notation "ClosureSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure.solveClosure
local notation "PositiveSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.solvePositive

def closedWeightedSolve (f : WeightedFormula) (t : Int) : Option Bool :=
  (ClosureSolve f t).orElse fun _=>PositiveSolve f t

theorem closed_weighted_exact (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : closedWeightedSolve f t=some b) :
    b=true↔CanonicalResidual.NAE.LowOccurrence.Weighted.FeasibleAt f t := by
  cases h : ClosureSolve f t with
  | some c =>
    exact CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure.solve_closure_exact f t b
      (by simpa [closedWeightedSolve,h] using hit)
  | none =>
    exact CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.solve_positive_exact f t b
      (by simpa [closedWeightedSolve,h] using hit)

theorem closed_weighted_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>closedWeightedSolve p.1 p.2)
    (encPair (encList (encPair (encClause encNat) encIntBin)) encIntBin) (encOption encBool) :=
  Recover.FourBoundary.or_else_poly
    CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure.solve_closure_poly
    CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.solve_positive_poly

def cliqueClosedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    closedWeightedSolve (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_closed_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueClosedBankDecide bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : closedWeightedSolve (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueClosedBankDecide,ps,good] using hit
    exact (closed_weighted_exact _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueClosedBankDecide,ps,good] at hit

def aggregateClosedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueClosedBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_closed_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateClosedBankDecide bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueClosedBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_closed_bank_exact reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateClosedDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateClosedBankDecide bs r.1 else none

theorem aggregate_closed_exact {e : Energy} {b : Bool} (hit : aggregateClosedDecide e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateClosedBankDecide bs r.1=some b := by simpa [aggregateClosedDecide,r,bs,good] using hit
    exact (aggregate_closed_bank_exact both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateClosedDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_closed_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueClosedBankDecide p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := closed_weighted_poly.comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_closed_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateClosedBankDecide p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := clique_closed_bank_poly.comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_closed_poly : ComputableInPolyTime aggregateClosedDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := aggregate_closed_bank_poly.comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def closedCombinedOracle (e : Energy) : Option Bool :=
  (aggregateClosedDecide e).orElse fun _=>tripleCombinedOracle e

theorem closed_combined_sound : AggregateOracleSound closedCombinedOracle := by
  intro e b hit
  cases h : aggregateClosedDecide e with
  | none => exact triple_combined_sound (show tripleCombinedOracle e=some b from by
      simpa [closedCombinedOracle,h] using hit)
  | some c => exact aggregate_closed_exact (show aggregateClosedDecide e=some b from by
      simpa [closedCombinedOracle,h] using hit)

theorem closed_combined_poly : ComputableInPolyTime closedCombinedOracle E O :=
  Recover.FourBoundary.or_else_poly aggregate_closed_poly triple_combined_poly

def closedUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide closedCombinedOracle e).orElse fun _=>tripleUnifiedDecide e

theorem closed_unified_exact {e : Energy} {b : Bool} (hit : closedUnifiedDecide e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide closedCombinedOracle e with
  | none => exact triple_unified_exact (show tripleUnifiedDecide e=some b from by
      simpa [closedUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide closedCombinedOracle e=some b := by
      simpa [closedUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=closedCombinedOracle) closed_combined_sound answer

theorem closed_unified_poly : ComputableInPolyTime closedUnifiedDecide E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly closed_combined_poly) triple_unified_poly

theorem closed_unified_preserves_triple {e : Energy} {b : Bool} (old : tripleUnifiedDecide e=some b) :
    closedUnifiedDecide e=some b := by
  cases h : aggregateOracleDecide closedCombinedOracle e with
  | none => simp [closedUnifiedDecide,h,old]
  | some c =>
    have found : closedUnifiedDecide e=some c := by simp [closedUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((closed_unified_exact found).trans (triple_unified_exact old).symm)
    simpa [eq] using found

def successiveSatBank : CliqueBank :=
  [([2,3,5],1),([3,4,5],3),([2,4,5],2),([1,2,5],3),([1,3,5],2),
   ([1,2],6),([4,5],2),([1,4,5],3),([1,4],6)]

def successiveNoBank : CliqueBank :=
  [([1,3,4],1),([2,4],2),([1,2,4],1),([2,3,4],3),
   ([1,4],2),([1,2],2),([3,4],6)]

theorem successive_sat_bank :
    cliqueTripleBankDecide successiveSatBank (cliqueBankFloor successiveSatBank)=none ∧
    cliqueClosedBankDecide successiveSatBank (cliqueBankFloor successiveSatBank)=some true := by decide +kernel

theorem successive_no_bank :
    cliqueTripleBankDecide successiveNoBank (cliqueBankFloor successiveNoBank)=none ∧
    cliqueClosedBankDecide successiveNoBank (cliqueBankFloor successiveNoBank)=some false := by decide +kernel

theorem P_eq_NP_of_closed_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,closedUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(closedUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput closed_unified_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using closed_unified_exact hit

#print axioms closed_weighted_exact
#print axioms closed_weighted_poly
#print axioms clique_closed_bank_exact
#print axioms aggregate_closed_exact
#print axioms clique_closed_bank_poly
#print axioms aggregate_closed_poly
#print axioms closed_unified_exact
#print axioms closed_unified_poly
#print axioms closed_unified_preserves_triple
#print axioms successive_sat_bank
#print axioms successive_no_bank
#print axioms P_eq_NP_of_closed_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
