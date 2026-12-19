import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateRelationSolver
import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

local notation "TriangleSolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure.solveTriangle

variable (k : Nat)

def cliqueTriangleBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    TriangleSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_triangle_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueTriangleBankDecide k bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : TriangleSolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueTriangleBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure.solve_triangle_exact k _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueTriangleBankDecide,ps,good] at hit

def aggregateTriangleBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueTriangleBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_triangle_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateTriangleBankDecide k bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueTriangleBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_triangle_bank_exact k reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateTriangleDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateTriangleBankDecide k bs r.1 else none

theorem aggregate_triangle_exact {e : Energy} {b : Bool} (hit : aggregateTriangleDecide k e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateTriangleBankDecide k bs r.1=some b := by simpa [aggregateTriangleDecide,r,bs,good] using hit
    exact (aggregate_triangle_bank_exact k both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateTriangleDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_triangle_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueTriangleBankDecide k p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure.solve_triangle_poly k).comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_triangle_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateTriangleBankDecide k p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := (clique_triangle_bank_poly k).comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_triangle_poly : ComputableInPolyTime (aggregateTriangleDecide k) E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := (aggregate_triangle_bank_poly k).comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def triangleCombinedOracle (e : Energy) : Option Bool :=
  (aggregateTriangleDecide k e).orElse fun _=>relationCombinedOracle k e

theorem triangle_combined_sound : AggregateOracleSound (triangleCombinedOracle k) := by
  intro e b hit
  cases h : aggregateTriangleDecide k e with
  | none => exact relation_combined_sound k (show relationCombinedOracle k e=some b from by
      simpa [triangleCombinedOracle,h] using hit)
  | some c => exact aggregate_triangle_exact k (show aggregateTriangleDecide k e=some b from by
      simpa [triangleCombinedOracle,h] using hit)

theorem triangle_combined_poly : ComputableInPolyTime (triangleCombinedOracle k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_triangle_poly k) (relation_combined_poly k)

def triangleUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide (triangleCombinedOracle k) e).orElse fun _=>relationUnifiedDecide k e

theorem triangle_unified_exact {e : Energy} {b : Bool} (hit : triangleUnifiedDecide k e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide (triangleCombinedOracle k) e with
  | none => exact relation_unified_exact k (show relationUnifiedDecide k e=some b from by
      simpa [triangleUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide (triangleCombinedOracle k) e=some b := by
      simpa [triangleUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=triangleCombinedOracle k) (triangle_combined_sound k) answer

theorem triangle_unified_poly : ComputableInPolyTime (triangleUnifiedDecide k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (triangle_combined_poly k)) (relation_unified_poly k)

theorem triangle_unified_preserves_relation {e : Energy} {b : Bool} (old : relationUnifiedDecide k e=some b) :
    triangleUnifiedDecide k e=some b := by
  cases h : aggregateOracleDecide (triangleCombinedOracle k) e with
  | none => simp [triangleUnifiedDecide,h,old]
  | some c =>
    have found : triangleUnifiedDecide k e=some c := by simp [triangleUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((triangle_unified_exact k found).trans (relation_unified_exact k old).symm)
    simpa [eq] using found

def triangleNoBank : CliqueBank := [
  ([1,3],2),
  ([2,3],2),
  ([1,2],3),
  ([1,2,5],4),
  ([3,4,5],2),
  ([3,4],3),
  ([2,4],4),
  ([1,3,5],1),
  ([2,5],3),
  ([1,4,5],2),
  ([3,5],5),
  ([2,3,4],2)]

def triangleSatBank : CliqueBank := [
  ([1,2],2),
  ([2,3],2),
  ([1,3],6),
  ([4,5],4),
  ([1,5],2),
  ([3,5],6),
  ([1,5,6],3),
  ([1,3,5],1),
  ([2,3,6],2),
  ([1,6],4),
  ([2,4,6],1),
  ([1,2,5],1)]

theorem triangle_no_bank :
    cliqueRelationBankDecide 3 triangleNoBank (cliqueBankFloor triangleNoBank+10)=none ∧
    cliqueTriangleBankDecide 3 triangleNoBank (cliqueBankFloor triangleNoBank+10)=some false := by decide +kernel

theorem triangle_sat_bank :
    cliqueRelationBankDecide 3 triangleSatBank (cliqueBankFloor triangleSatBank+15)=none ∧
    cliqueTriangleBankDecide 3 triangleSatBank (cliqueBankFloor triangleSatBank+15)=some true := by decide +kernel

theorem P_eq_NP_of_triangle_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,triangleUnifiedDecide k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(triangleUnifiedDecide k e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput (triangle_unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using triangle_unified_exact k hit

#print axioms clique_triangle_bank_exact
#print axioms aggregate_triangle_exact
#print axioms clique_triangle_bank_poly
#print axioms aggregate_triangle_poly
#print axioms triangle_unified_exact
#print axioms triangle_unified_poly
#print axioms triangle_unified_preserves_relation
#print axioms triangle_no_bank
#print axioms triangle_sat_bank
#print axioms P_eq_NP_of_triangle_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
