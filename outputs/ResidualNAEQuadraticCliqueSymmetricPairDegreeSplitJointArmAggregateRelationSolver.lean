import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateBoundedSolver
import ResidualColourNeighbourhoodBoundaryNAEWeightedRelationClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

local notation "RelationSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Relations.solveRelations

variable (k : Nat)

def cliqueRelationBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    RelationSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_relation_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueRelationBankDecide k bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : RelationSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueRelationBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Relations.solve_relations_exact k _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueRelationBankDecide,ps,good] at hit

def aggregateRelationBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueRelationBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_relation_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateRelationBankDecide k bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueRelationBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_relation_bank_exact k reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateRelationDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateRelationBankDecide k bs r.1 else none

theorem aggregate_relation_exact {e : Energy} {b : Bool} (hit : aggregateRelationDecide k e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateRelationBankDecide k bs r.1=some b := by simpa [aggregateRelationDecide,r,bs,good] using hit
    exact (aggregate_relation_bank_exact k both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateRelationDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_relation_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueRelationBankDecide k p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Relations.solve_relations_poly k).comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_relation_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateRelationBankDecide k p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := (clique_relation_bank_poly k).comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_relation_poly : ComputableInPolyTime (aggregateRelationDecide k) E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := (aggregate_relation_bank_poly k).comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def relationCombinedOracle (e : Energy) : Option Bool :=
  (aggregateRelationDecide k e).orElse fun _=>boundedCombinedOracle k e

theorem relation_combined_sound : AggregateOracleSound (relationCombinedOracle k) := by
  intro e b hit
  cases h : aggregateRelationDecide k e with
  | none => exact bounded_combined_sound k (show boundedCombinedOracle k e=some b from by
      simpa [relationCombinedOracle,h] using hit)
  | some c => exact aggregate_relation_exact k (show aggregateRelationDecide k e=some b from by
      simpa [relationCombinedOracle,h] using hit)

theorem relation_combined_poly : ComputableInPolyTime (relationCombinedOracle k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_relation_poly k) (bounded_combined_poly k)

def relationUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide (relationCombinedOracle k) e).orElse fun _=>boundedUnifiedDecide k e

theorem relation_unified_exact {e : Energy} {b : Bool} (hit : relationUnifiedDecide k e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide (relationCombinedOracle k) e with
  | none => exact bounded_unified_exact k (show boundedUnifiedDecide k e=some b from by
      simpa [relationUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide (relationCombinedOracle k) e=some b := by
      simpa [relationUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=relationCombinedOracle k) (relation_combined_sound k) answer

theorem relation_unified_poly : ComputableInPolyTime (relationUnifiedDecide k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (relation_combined_poly k)) (bounded_unified_poly k)

theorem relation_unified_preserves_bounded {e : Energy} {b : Bool} (old : boundedUnifiedDecide k e=some b) :
    relationUnifiedDecide k e=some b := by
  cases h : aggregateOracleDecide (relationCombinedOracle k) e with
  | none => simp [relationUnifiedDecide,h,old]
  | some c =>
    have found : relationUnifiedDecide k e=some c := by simp [relationUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((relation_unified_exact k found).trans (bounded_unified_exact k old).symm)
    simpa [eq] using found

def relationNoBank : CliqueBank :=
  [([1,3,5],7),([2,4,5],7),([1,2,3],4),([1,3],14),([2,3],2),([1,2,4],5),
   ([1,5],8),([2,3,5],4),([3,4,5],2),([1,2],4),([2,5],10)]

def relationSatBank : CliqueBank :=
  [([3,4,5],4),([2,3,4],8),([3,5],6),([1,4,5],7),([1,3,4],1),
   ([1,2,5],1),([2,3,5],6),([1,4],4),([2,3],4)]

theorem relation_no_bank :
    cliqueBoundedBankDecide 4 relationNoBank (cliqueBankFloor relationNoBank)=none ∧
    cliqueRelationBankDecide 3 relationNoBank (cliqueBankFloor relationNoBank)=some false := by decide +kernel

theorem relation_sat_bank :
    cliqueBoundedBankDecide 4 relationSatBank (cliqueBankFloor relationSatBank)=none ∧
    cliqueRelationBankDecide 3 relationSatBank (cliqueBankFloor relationSatBank)=some true := by decide +kernel

theorem P_eq_NP_of_relation_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,relationUnifiedDecide k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(relationUnifiedDecide k e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput (relation_unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using relation_unified_exact k hit

#print axioms clique_relation_bank_exact
#print axioms aggregate_relation_exact
#print axioms clique_relation_bank_poly
#print axioms aggregate_relation_poly
#print axioms relation_unified_exact
#print axioms relation_unified_poly
#print axioms relation_unified_preserves_bounded
#print axioms relation_no_bank
#print axioms relation_sat_bank
#print axioms P_eq_NP_of_relation_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
