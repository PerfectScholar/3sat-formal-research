import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateClosedSolver
import ResidualColourNeighbourhoodBoundaryNAEWeightedBoundedPivotClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

local notation "BoundedSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded.solveBounded

variable (k : Nat)

def cliqueBoundedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    BoundedSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_bounded_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueBoundedBankDecide k bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : BoundedSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueBoundedBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded.solve_bounded_exact k _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueBoundedBankDecide,ps,good] at hit

def aggregateBoundedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueBoundedBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_bounded_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateBoundedBankDecide k bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueBoundedBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_bounded_bank_exact k reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateBoundedDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateBoundedBankDecide k bs r.1 else none

theorem aggregate_bounded_exact {e : Energy} {b : Bool} (hit : aggregateBoundedDecide k e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateBoundedBankDecide k bs r.1=some b := by simpa [aggregateBoundedDecide,r,bs,good] using hit
    exact (aggregate_bounded_bank_exact k both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateBoundedDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_bounded_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueBoundedBankDecide k p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded.solve_bounded_poly k).comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_bounded_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateBoundedBankDecide k p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := (clique_bounded_bank_poly k).comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_bounded_poly : ComputableInPolyTime (aggregateBoundedDecide k) E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := (aggregate_bounded_bank_poly k).comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def boundedCombinedOracle (e : Energy) : Option Bool :=
  (aggregateBoundedDecide k e).orElse fun _=>closedCombinedOracle e

theorem bounded_combined_sound : AggregateOracleSound (boundedCombinedOracle k) := by
  intro e b hit
  cases h : aggregateBoundedDecide k e with
  | none => exact closed_combined_sound (show closedCombinedOracle e=some b from by
      simpa [boundedCombinedOracle,h] using hit)
  | some c => exact aggregate_bounded_exact k (show aggregateBoundedDecide k e=some b from by
      simpa [boundedCombinedOracle,h] using hit)

theorem bounded_combined_poly : ComputableInPolyTime (boundedCombinedOracle k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_bounded_poly k) closed_combined_poly

def boundedUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide (boundedCombinedOracle k) e).orElse fun _=>closedUnifiedDecide e

theorem bounded_unified_exact {e : Energy} {b : Bool} (hit : boundedUnifiedDecide k e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide (boundedCombinedOracle k) e with
  | none => exact closed_unified_exact (show closedUnifiedDecide e=some b from by
      simpa [boundedUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide (boundedCombinedOracle k) e=some b := by
      simpa [boundedUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=boundedCombinedOracle k) (bounded_combined_sound k) answer

theorem bounded_unified_poly : ComputableInPolyTime (boundedUnifiedDecide k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (bounded_combined_poly k)) closed_unified_poly

theorem bounded_unified_preserves_closed {e : Energy} {b : Bool} (old : closedUnifiedDecide e=some b) :
    boundedUnifiedDecide k e=some b := by
  cases h : aggregateOracleDecide (boundedCombinedOracle k) e with
  | none => simp [boundedUnifiedDecide,h,old]
  | some c =>
    have found : boundedUnifiedDecide k e=some c := by simp [boundedUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((bounded_unified_exact k found).trans (closed_unified_exact old).symm)
    simpa [eq] using found

def fourNoBank : CliqueBank :=
  [([1,2],6),([2,3,4],1),([1,3,4],2),([2,4],4),([3,4],6),([1,2,3],2),([1,4],6)]

def fourSatBank : CliqueBank :=
  [([2,3,5],1),([3,4],4),([1,4,5],2),([2,4,5],3),([1,3,5],2),
   ([1,5],6),([1,2,3],2),([2,5],2)]

theorem four_no_bank :
    cliqueClosedBankDecide fourNoBank (cliqueBankFloor fourNoBank)=none ∧
    cliqueBoundedBankDecide 4 fourNoBank (cliqueBankFloor fourNoBank)=some false ∧
    cliqueBoundedBankDecide 4 fourNoBank (cliqueBankFloor fourNoBank+8)=some true := by decide +kernel

theorem four_sat_bank :
    cliqueClosedBankDecide fourSatBank (cliqueBankFloor fourSatBank)=none ∧
    cliqueBoundedBankDecide 4 fourSatBank (cliqueBankFloor fourSatBank)=some true := by decide +kernel

theorem P_eq_NP_of_bounded_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,boundedUnifiedDecide k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(boundedUnifiedDecide k e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput (bounded_unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using bounded_unified_exact k hit

#print axioms clique_bounded_bank_exact
#print axioms aggregate_bounded_exact
#print axioms clique_bounded_bank_poly
#print axioms aggregate_bounded_poly
#print axioms bounded_unified_exact
#print axioms bounded_unified_poly
#print axioms bounded_unified_preserves_closed
#print axioms four_no_bank
#print axioms four_sat_bank
#print axioms P_eq_NP_of_bounded_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

