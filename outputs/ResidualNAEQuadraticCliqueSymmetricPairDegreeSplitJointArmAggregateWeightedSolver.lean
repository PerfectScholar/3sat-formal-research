import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateFloorSolverNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

local notation "WeightedRow" => CanonicalResidual.NAE.LowOccurrence.Weighted.WeightedRow
local notation "WeightedFormula" => CanonicalResidual.NAE.LowOccurrence.Weighted.WeightedFormula

def cliqueProjectionPenalty (p : CliqueProjection) : Int :=
  if p.1.length=p.2.1+2 then 4*p.2.2 else 8*p.2.2

def cliqueWeightedRow (p : CliqueProjection) : WeightedRow :=
  (p.1.map (fun v=>(v,true)),cliqueProjectionPenalty p)

def cliqueWeightedBank (ps : CliqueProjectionBank) : WeightedFormula :=
  ps.map cliqueWeightedRow

theorem clique_projection_penalty_exact (p : CliqueProjection)
    (gap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3) :
    cliqueProjectionPenalty p=
      p.2.2*(((p.1.length-p.2.1:Nat):Int)^2-((cliqueProjectedSize p%2:Nat):Int)) := by
  rcases gap with h|h
  · have g : p.1.length-p.2.1=2 := by omega
    have parity : cliqueProjectedSize p%2=0 := by unfold cliqueProjectedSize; omega
    rw [g,parity]
    simp [cliqueProjectionPenalty,h]
    ring
  · have g : p.1.length-p.2.1=3 := by omega
    have parity : cliqueProjectedSize p%2=1 := by unfold cliqueProjectedSize; omega
    have ne : p.1.length≠p.2.1+2 := by omega
    rw [g,parity]
    simp [cliqueProjectionPenalty,ne]
    ring

theorem clique_weighted_row_mix (p : CliqueProjection) (a : Nat→Bool) :
    CanonicalResidual.NAE.LowOccurrence.Mix a (cliqueWeightedRow p).1↔cliqueProjectionMixed p a := by
  have eq := clique_projection_positive_eval [p] a
  have localEq := clique_projection_nae_exact p a
  have read : (cliqueProjectionPositive [p]).evalNAE a=true↔
      CanonicalResidual.NAE.LowOccurrence.Mix a (cliqueWeightedRow p).1 := by
    simp [cliqueProjectionPositive,cliqueWeightedRow,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,
      CanonicalResidual.NAE.LowOccurrence.Mix,Bool.and_eq_true]
  have same : cliqueProjectionBankNAE [p]=cliqueProjectionNAE p := by simp [cliqueProjectionBankNAE]
  rw [same] at eq
  exact read.symm.trans (eq.trans localEq)

theorem clique_weighted_row_score (p : CliqueProjection) (a : Nat→Bool)
    (gap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3) :
    cliqueProjectedScore p a=cliqueProjectionFloorScore p+
      CanonicalResidual.NAE.LowOccurrence.Weighted.penalty (cliqueWeightedRow p).2 (cliqueWeightedRow p).1 a := by
  rw [clique_projected_gap_two_three p gap a,←clique_projection_penalty_exact p gap]
  by_cases mixed : cliqueProjectionMixed p a
  · rw [CanonicalResidual.NAE.LowOccurrence.Weighted.penalty_of_mix _
      ((clique_weighted_row_mix p a).mpr mixed),ite_eq_left mixed]
  · have no : ¬CanonicalResidual.NAE.LowOccurrence.Mix a (cliqueWeightedRow p).1 :=
      fun h=>mixed ((clique_weighted_row_mix p a).mp h)
    rw [CanonicalResidual.NAE.LowOccurrence.Weighted.penalty_of_not_mix _ no,ite_eq_right mixed]
    rfl

theorem clique_weighted_bank_score (ps : CliqueProjectionBank) (a : Nat→Bool)
    (small : CliqueSmallGapBank ps) :
    cliqueProjectionBankScore ps a=cliqueProjectionBankFloorScore ps+
      CanonicalResidual.NAE.LowOccurrence.Weighted.cost (cliqueWeightedBank ps) a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := clique_weighted_row_score p a (small p List.mem_cons_self).2
    have tail := ih (fun q qm=>small q (List.mem_cons_of_mem _ qm))
    change cliqueProjectedScore p a+cliqueProjectionBankScore ps a=
      (cliqueProjectionFloorScore p+cliqueProjectionBankFloorScore ps)+
      (CanonicalResidual.NAE.LowOccurrence.Weighted.penalty (cliqueWeightedRow p).2 (cliqueWeightedRow p).1 a+
        CanonicalResidual.NAE.LowOccurrence.Weighted.cost (cliqueWeightedBank ps) a)
    omega

theorem clique_weighted_nonnegative (ps : CliqueProjectionBank) (small : CliqueSmallGapBank ps) :
    ∀ r∈cliqueWeightedBank ps,0≤r.2 := by
  intro r rm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp rm
  have w := (small p pm).1
  change 0≤cliqueProjectionPenalty p
  unfold cliqueProjectionPenalty
  split <;> omega

theorem clique_bank_weighted_exact (bs : CliqueBank) (t : Int) (valid : cliqueBankValid bs=true)
    (small : CliqueSmallGapBank (cliqueProjectBank bs)) :
    Feasible (t,cliqueBankRows bs)↔
      CanonicalResidual.NAE.LowOccurrence.Weighted.FeasibleAt (cliqueWeightedBank (cliqueProjectBank bs))
        (2*(t-cliqueBankFloor bs)) := by
  rw [clique_bank_project_exact bs valid t]
  unfold CanonicalResidual.NAE.LowOccurrence.Weighted.FeasibleAt
  apply exists_congr
  intro a
  rw [clique_weighted_bank_score _ a small,clique_bank_projection_floor_score]
  omega

def cliqueWeightedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let ps := cliqueProjectBank bs
  if cliqueBankValid bs && cliqueSmallGapBankCheck ps then
    CanonicalResidual.NAE.LowOccurrence.Weighted.solve (cliqueWeightedBank ps) (2*(t-cliqueBankFloor bs))
  else none

theorem clique_weighted_bank_decide_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (hit : cliqueWeightedBankDecide bs t=some b) : b=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases good : (cliqueBankValid bs && cliqueSmallGapBankCheck ps)=true
  · have both := Bool.and_eq_true_iff.mp good
    have small := (clique_small_gap_bank_check_exact ps).mp both.2
    have reply : CanonicalResidual.NAE.LowOccurrence.Weighted.solve (cliqueWeightedBank ps)
        (2*(t-cliqueBankFloor bs))=some b := by simpa [cliqueWeightedBankDecide,ps,good] using hit
    exact (CanonicalResidual.NAE.LowOccurrence.Weighted.solve_exact _ _ _ reply).trans
      (clique_bank_weighted_exact bs t both.1 small).symm
  · simp [cliqueWeightedBankDecide,ps,good] at hit

theorem clique_weighted_bank_degree_two_complete (bs : CliqueBank) (t : Int)
    (valid : cliqueBankValid bs=true) (good : cliqueSmallGapBankCheck (cliqueProjectBank bs)=true)
    (degree : ∀ v,CanonicalResidual.NAE.LowOccurrence.Weighted.degree (cliqueWeightedBank (cliqueProjectBank bs)) v≤2) :
    ∃ b,cliqueWeightedBankDecide bs t=some b := by
  have small := (clique_small_gap_bank_check_exact _).mp good
  obtain ⟨b,reply⟩ := CanonicalResidual.NAE.LowOccurrence.Weighted.solve_complete _
    (2*(t-cliqueBankFloor bs)) (clique_weighted_nonnegative _ small) degree
  exact ⟨b,by simp [cliqueWeightedBankDecide,valid,good,reply]⟩

def aggregateWeightedBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueWeightedBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_weighted_bank_decide_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateWeightedBankDecide bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueWeightedBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_weighted_bank_decide_exact reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateWeightedDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateWeightedBankDecide bs r.1 else none

theorem aggregate_weighted_decide_exact {e : Energy} {b : Bool} (hit : aggregateWeightedDecide e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateWeightedBankDecide bs r.1=some b := by
      simpa [aggregateWeightedDecide,r,bs,good] using hit
    exact (aggregate_weighted_bank_decide_exact both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateWeightedDecide,r,bs,good] at hit

#print axioms clique_projection_penalty_exact
#print axioms clique_weighted_row_score
#print axioms clique_weighted_bank_score
#print axioms clique_bank_weighted_exact
#print axioms clique_weighted_bank_decide_exact
#print axioms clique_weighted_bank_degree_two_complete
#print axioms aggregate_weighted_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

