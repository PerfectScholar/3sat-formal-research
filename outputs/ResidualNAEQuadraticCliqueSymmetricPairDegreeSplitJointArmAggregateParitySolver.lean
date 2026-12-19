import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateTriangleSolver
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

local notation "ParitySolve" => CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityClosure.solveParity

variable (k : Nat)

def cliqueParityBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    ParitySolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_parity_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueParityBankDecide k bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : ParitySolve k (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))=some b := by
      simpa [cliqueParityBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityClosure.solve_parity_exact k _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueParityBankDecide,ps,good] at hit

def aggregateParityBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueParityBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_parity_bank_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateParityBankDecide k bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueParityBankDecide k rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_parity_bank_exact k reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateParityDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateParityBankDecide k bs r.1 else none

theorem aggregate_parity_exact {e : Energy} {b : Bool} (hit : aggregateParityDecide k e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateParityBankDecide k bs r.1=some b := by simpa [aggregateParityDecide,r,bs,good] using hit
    exact (aggregate_parity_bank_exact k both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateParityDecide,r,bs,good] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEnergy
private abbrev Fs := encList (encPair (encList N) I)

theorem clique_parity_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueParityBankDecide k p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let ps := clique_project_bank_poly.comp bs
  let target := intBin_mul' (const 2) (intBin_sub' t (clique_bank_floor_poly.comp bs))
  let result := (CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityClosure.solve_parity_poly k).comp
    ((clique_weighted_bank_poly.comp ps).prod target)
  exact (bool_and' (clique_bank_valid_poly.comp bs) (clique_small_gap_bank_check_poly.comp ps)).ite result (const none)

theorem aggregate_parity_bank_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateParityBankDecide k p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let delta := intBin_sub' (clique_bank_floor_poly.comp original.fst') (clique_bank_floor_poly.comp rs)
  let solve := (clique_parity_bank_poly k).comp (rs.prod (intBin_sub' original.snd' delta))
  exact solve.comp ((id' (encIn:=X)).prod ((clique_peel_run_with_poly clique_sharp_can_peel_poly).comp (fst Fs I)))

theorem aggregate_parity_poly : ComputableInPolyTime (aggregateParityDecide k) E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := (aggregate_parity_bank_poly k).comp (bs.prod e.fst')
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let body := valid.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I (encList encCoupling))))).comp Recover.normalize_poly

def parityCombinedOracle (e : Energy) : Option Bool :=
  (aggregateParityDecide k e).orElse fun _=>triangleCombinedOracle k e

theorem parity_combined_sound : AggregateOracleSound (parityCombinedOracle k) := by
  intro e b hit
  cases h : aggregateParityDecide k e with
  | none => exact triangle_combined_sound k (show triangleCombinedOracle k e=some b from by
      simpa [parityCombinedOracle,h] using hit)
  | some c => exact aggregate_parity_exact k (show aggregateParityDecide k e=some b from by
      simpa [parityCombinedOracle,h] using hit)

theorem parity_combined_poly : ComputableInPolyTime (parityCombinedOracle k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_parity_poly k) (triangle_combined_poly k)

def parityUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide (parityCombinedOracle k) e).orElse fun _=>triangleUnifiedDecide k e

theorem parity_unified_exact {e : Energy} {b : Bool} (hit : parityUnifiedDecide k e=some b) : b=true↔Feasible e := by
  cases h : aggregateOracleDecide (parityCombinedOracle k) e with
  | none => exact triangle_unified_exact k (show triangleUnifiedDecide k e=some b from by
      simpa [parityUnifiedDecide,h] using hit)
  | some c =>
    have answer : aggregateOracleDecide (parityCombinedOracle k) e=some b := by
      simpa [parityUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=parityCombinedOracle k) (parity_combined_sound k) answer

theorem parity_unified_poly : ComputableInPolyTime (parityUnifiedDecide k) E O :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (parity_combined_poly k)) (triangle_unified_poly k)

theorem parity_unified_preserves_triangle {e : Energy} {b : Bool} (old : triangleUnifiedDecide k e=some b) :
    parityUnifiedDecide k e=some b := by
  cases h : aggregateOracleDecide (parityCombinedOracle k) e with
  | none => simp [parityUnifiedDecide,h,old]
  | some c =>
    have found : parityUnifiedDecide k e=some c := by simp [parityUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((parity_unified_exact k found).trans (triangle_unified_exact k old).symm)
    simpa [eq] using found

def parityNoBank : CliqueBank := [
  ([1,2],2),
  ([2,3],2),
  ([3,4],2),
  ([4,5],2),
  ([1,5],2),
  ([2,3,6],4),
  ([3,6],1),
  ([4,5,6],2),
  ([2,4,5],3),
  ([1,2,7],2),
  ([4,6],3),
  ([1,6],2),
  ([5,6],2),
  ([2,3,7],3),
  ([2,5,7],5),
  ([3,7],1)]

def paritySatBank : CliqueBank := [
  ([2,3],2),
  ([3,4],2),
  ([4,5],2),
  ([1,5],2),
  ([2,4,6],2),
  ([3,4,5],3),
  ([1,2],4),
  ([5,6],4),
  ([1,5,6],1),
  ([1,3,5],1),
  ([1,6],1),
  ([1,3,6],1)]

theorem parity_no_bank :
    cliqueTriangleBankDecide 3 parityNoBank (cliqueBankFloor parityNoBank+8)=none ∧
    cliqueParityBankDecide 3 parityNoBank (cliqueBankFloor parityNoBank+8)=some false := by decide +kernel

theorem parity_sat_bank :
    cliqueTriangleBankDecide 3 paritySatBank (cliqueBankFloor paritySatBank+8)=none ∧
    cliqueParityBankDecide 3 paritySatBank (cliqueBankFloor paritySatBank+8)=some true := by decide +kernel

theorem P_eq_NP_of_parity_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,parityUnifiedDecide k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(parityUnifiedDecide k e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput (parity_unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using parity_unified_exact k hit

#print axioms clique_parity_bank_exact
#print axioms aggregate_parity_exact
#print axioms clique_parity_bank_poly
#print axioms aggregate_parity_poly
#print axioms parity_unified_exact
#print axioms parity_unified_poly
#print axioms parity_unified_preserves_triangle
#print axioms parity_no_bank
#print axioms parity_sat_bank
#print axioms P_eq_NP_of_parity_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
