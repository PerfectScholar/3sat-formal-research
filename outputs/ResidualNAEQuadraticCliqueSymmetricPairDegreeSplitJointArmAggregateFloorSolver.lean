import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWideBankNative
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceSolve

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.LowDegreeSolver
  (solveLow solve_low_exact solve_low_poly degree_two_decided)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def cliqueProjectionPositive (ps : CliqueProjectionBank) : CNF Nat :=
  ps.map fun p=>p.1.map (fun v=>(v,true))

private theorem clique_positive_flip (xs : List Nat) (a : Nat→Bool) :
    Clause.eval (fun v=> !(a v)) (xs.map (fun v=>(v,true)))=
      Clause.eval a (xs.map (fun v=>(v,false))) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,mem,hit⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ⟨(v,false),List.mem_map_of_mem hv,by simpa [Literal.eval] using hit⟩
  · rintro ⟨l,mem,hit⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ⟨(v,true),List.mem_map_of_mem hv,by simpa [Literal.eval] using hit⟩

theorem clique_projection_positive_eval (ps : CliqueProjectionBank) (a : Nat→Bool) :
    (cliqueProjectionPositive ps).evalNAE a=true↔(cliqueProjectionBankNAE ps).eval a=true := by
  induction ps with
  | nil => simp [cliqueProjectionPositive,cliqueProjectionBankNAE,CNF.evalNAE]
  | cons p ps ih =>
    unfold CNF.evalNAE at ih ⊢
    simp only [cliqueProjectionPositive,List.map_cons,CNF.eval_cons,Bool.and_eq_true_iff,
      cliqueProjectionBankNAE,List.flatMap_cons,CNF.eval_append,cliqueProjectionNAE,CNF.eval_nil,Bool.and_true] at *
    rw [clique_positive_flip]
    tauto

theorem clique_projection_positive_sat (ps : CliqueProjectionBank) :
    (cliqueProjectionPositive ps).NAESatisfiable↔(cliqueProjectionBankNAE ps).Satisfiable :=
  exists_congr (clique_projection_positive_eval ps)

theorem clique_projection_factor_floor_score (b : CliqueFactor) (bs : CliqueBank) :
    cliqueProjectionFloorScore (cliqueProjectFactor b bs)=2*cliqueFactorFloor b := by
  unfold cliqueProjectionFloorScore cliqueFactorFloor minimum
  rw [clique_projected_size]
  have eq : ((b.1.length%2:Nat):Int)-(b.1.length:Int)= -2*((b.1.length/2:Nat):Int) := by omega
  rw [eq]
  change b.2*(-2*((b.1.length/2:Nat):Int))=2*(-(b.2*((b.1.length/2:Nat):Int)))
  ring

theorem clique_bank_projection_floor_score (bs : CliqueBank) :
    cliqueProjectionBankFloorScore (cliqueProjectBank bs)=2*cliqueBankFloor bs := by
  unfold cliqueProjectionBankFloorScore cliqueProjectBank cliqueBankFloor
  simp only [List.map_map,Function.comp_def,clique_projection_factor_floor_score,List.sum_map_mul_left]

theorem clique_bank_positive_floor_exact (bs : CliqueBank) (valid : cliqueBankValid bs=true)
    (good : CliqueSmallGapBank (cliqueProjectBank bs)) :
    Feasible (cliqueBankFloor bs,cliqueBankRows bs)↔
      (cliqueProjectionPositive (cliqueProjectBank bs)).NAESatisfiable :=
  (clique_small_gap_bank_floor_sat bs valid (cliqueBankFloor bs) good
    (clique_bank_projection_floor_score bs).symm).trans
      (clique_projection_positive_sat (cliqueProjectBank bs)).symm

def cliqueFloorBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  if !cliqueBankValid bs then none
  else if t<cliqueBankFloor bs then some false
  else
    let ps := cliqueProjectBank bs
    if cliqueSmallGapBankCheck ps then
      match solveLow (cliqueProjectionPositive ps) with
      | some true=>some true
      | some false=>if t=cliqueBankFloor bs then some false else none
      | none=>none
    else none

theorem clique_floor_bank_decide_exact {bs : CliqueBank} {t : Int} {out : Bool}
    (hit : cliqueFloorBankDecide bs t=some out) :
    out=true↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases valid : cliqueBankValid bs=true
  · by_cases low : t<cliqueBankFloor bs
    · have eq : out=false := by simpa [cliqueFloorBankDecide,valid,low] using hit.symm
      subst out
      have no : ¬Feasible (t,cliqueBankRows bs) := by
        rintro ⟨a,paid⟩
        have floor := clique_bank_floor bs valid a
        have lt : (t:ℚ)<(cliqueBankFloor bs:ℚ) := by exact_mod_cast low
        exact not_le_of_gt lt (floor.trans paid)
      simp [no]
    · by_cases good : cliqueSmallGapBankCheck ps=true
      · have view := clique_bank_positive_floor_exact bs valid (clique_small_gap_bank_check_exact ps |>.mp good)
        cases reply : solveLow (cliqueProjectionPositive ps) with
        | none => simp [cliqueFloorBankDecide,valid,low,ps,good,reply] at hit
        | some b =>
          have exact' := solve_low_exact reply
          cases b with
          | true =>
            have eq : out=true := by simpa [cliqueFloorBankDecide,valid,low,ps,good,reply] using hit.symm
            subst out
            obtain ⟨a,paid⟩ := view.mpr (exact'.mp rfl)
            have le : (cliqueBankFloor bs:ℚ)≤(t:ℚ) := by exact_mod_cast le_of_not_gt low
            simp only [true_iff]
            exact ⟨a,paid.trans le⟩
          | false =>
            by_cases equal : t=cliqueBankFloor bs
            · have eq : out=false := by simpa [cliqueFloorBankDecide,valid,low,ps,good,reply,equal] using hit.symm
              subst out
              rw [equal,view,← exact']
            · simp [cliqueFloorBankDecide,valid,low,ps,good,reply,equal] at hit
      · simp [cliqueFloorBankDecide,valid,low,ps,good] at hit
  · simp [cliqueFloorBankDecide,valid] at hit

theorem clique_floor_degree_two_decided {bs : CliqueBank} (valid : cliqueBankValid bs=true)
    (good : cliqueSmallGapBankCheck (cliqueProjectBank bs)=true)
    (degree : ∀ x,(cliqueProjectionPositive (cliqueProjectBank bs)).vars.count x≤2) :
    (cliqueFloorBankDecide bs (cliqueBankFloor bs)).isSome=true := by
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (degree_two_decided degree)
  cases b <;> simp [cliqueFloorBankDecide,valid,good,reply]

def aggregateFloorBankDecide (bs : CliqueBank) (t : Int) : Option Bool :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueFloorBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_floor_bank_decide_exact {bs : CliqueBank} {t : Int} {b : Bool}
    (valid : cliqueBankValid bs=true) (hit : aggregateFloorBankDecide bs t=some b) :
    b=true↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have reply : cliqueFloorBankDecide rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some b := hit
  exact (clique_floor_bank_decide_exact reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateFloorDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then aggregateFloorBankDecide bs r.1 else none

theorem aggregate_floor_decide_exact {e : Energy} {b : Bool} (hit : aggregateFloorDecide e=some b) :
    b=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases good : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · have both := Bool.and_eq_true_iff.mp good
    have reply : aggregateFloorBankDecide bs r.1=some b := by simpa [aggregateFloorDecide,r,bs,good] using hit
    exact (aggregate_floor_bank_decide_exact both.2 reply).trans ((clique_bank_check_exact both.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateFloorDecide,r,bs,good] at hit

#print axioms clique_projection_positive_eval
#print axioms clique_bank_projection_floor_score
#print axioms clique_bank_positive_floor_exact
#print axioms clique_floor_bank_decide_exact
#print axioms clique_floor_degree_two_decided
#print axioms aggregate_floor_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

