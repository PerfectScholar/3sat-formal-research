import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateMinorityCost
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateOracleEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def cliqueProjectionCanCompile (p : CliqueProjection) : Bool :=
  p.2.1==0 || (p.1.length==3 && p.2.1==1)

def cliqueProjectionWeight (p : CliqueProjection) : Int :=
  if p.2.1=0 then 2*p.2.2 else p.2.2

def cliqueProjectionShift (p : CliqueProjection) : Int :=
  if p.2.1=0 then 0 else 3*p.2.2

def cliqueProjectionRows (p : CliqueProjection) : List Coupling := uniform p.1 (cliqueProjectionWeight p)

theorem clique_projection_no_private (p : CliqueProjection) (a : Nat→Bool) (none : p.2.1=0) :
    (cliqueProjectedScore p a:ℚ)=2*energyCost a (uniform p.1 p.2.2) := by
  have count : cliqueProjectedCount p a=p.1.countP a := by
    unfold cliqueProjectedCount cliqueClampCount
    simp [none]
  have len : cliqueProjectedSize p=p.1.length := by simp [cliqueProjectedSize,none]
  unfold cliqueProjectedScore
  rw [count,len]
  exact clique_count_score_read (p.1,p.2.2) a

theorem clique_projection_triangle_one_private (p : CliqueProjection) (a : Nat→Bool)
    (size : p.1.length=3) (hidden : p.2.1=1) :
    (cliqueProjectedScore p a:ℚ)=energyCost a (uniform p.1 p.2.2)-3*(p.2.2:ℚ) := by
  let k := p.1.countP a
  have small : k ≤ 3 := (List.countP_le_length ..).trans_eq size
  have read := uniform_square a p.1 p.2.2
  rw [tally_count,size] at read
  change 2*energyCost a (uniform p.1 p.2.2)=(p.2.2:ℚ)*((((2*(k:Int)-3:Int):ℚ)^2)-3) at read
  have values : k=0∨k=1∨k=2∨k=3 := by omega
  have eq : cliqueProjectedScore p a=
      cliqueCountScore 4 (cliqueClampCount 4 k (k+1)) p.2.2 := by
    unfold cliqueProjectedScore cliqueProjectedCount cliqueProjectedSize
    rw [size,hidden]
  rw [eq]
  rcases values with h|h|h|h <;>
    rw [h] at read <;>
    norm_num [cliqueCountScore,cliqueCountDeviation,cliqueClampCount,h] at read ⊢ <;> linarith

theorem clique_projection_compile_exact (p : CliqueProjection) (a : Nat→Bool)
    (ok : cliqueProjectionCanCompile p=true) :
    (cliqueProjectedScore p a:ℚ)=energyCost a (cliqueProjectionRows p)-(cliqueProjectionShift p:ℚ) := by
  by_cases none : p.2.1=0
  · rw [clique_projection_no_private p a none]
    have base := uniform_square a p.1 p.2.2
    have twice := uniform_square a p.1 (2*p.2.2)
    simp [cliqueProjectionRows,cliqueProjectionWeight,cliqueProjectionShift,none]
    push_cast at twice
    linarith
  · have both : p.1.length=3 ∧ p.2.1=1 := by
      simpa [cliqueProjectionCanCompile,none] using ok
    rw [clique_projection_triangle_one_private p a both.1 both.2]
    simp [cliqueProjectionRows,cliqueProjectionWeight,cliqueProjectionShift,none]

def cliqueProjectionCompileRows (ps : CliqueProjectionBank) : List Coupling :=
  ps.flatMap cliqueProjectionRows

def cliqueProjectionCompileShift (ps : CliqueProjectionBank) : Int :=
  (ps.map cliqueProjectionShift).sum

theorem clique_projection_bank_compile_exact (ps : CliqueProjectionBank) (a : Nat→Bool)
    (ok : ps.all cliqueProjectionCanCompile=true) :
    (cliqueProjectionBankScore ps a:ℚ)=
      energyCost a (cliqueProjectionCompileRows ps)-(cliqueProjectionCompileShift ps:ℚ) := by
  induction ps with
  | nil => simp [cliqueProjectionBankScore,cliqueProjectionCompileRows,cliqueProjectionCompileShift,energyCost]
  | cons p ps ih =>
    have bits := Bool.and_eq_true_iff.mp ok
    have localEq := clique_projection_compile_exact p a bits.1
    have rest := ih bits.2
    simp only [cliqueProjectionBankScore,cliqueProjectionCompileRows,cliqueProjectionCompileShift,List.map_cons,
      List.sum_cons,Int.cast_add,List.flatMap_cons,energyCost,List.map_append,List.sum_append] at *
    linarith

def cliqueProjectedEnergy (bs : CliqueBank) (t : Int) : Option Energy :=
  let ps := cliqueProjectBank bs
  if ps.all cliqueProjectionCanCompile then
    some (2*t+cliqueProjectionCompileShift ps,cliqueProjectionCompileRows ps)
  else none

theorem clique_projected_energy_exact {bs : CliqueBank} {t : Int} {r : Energy}
    (valid : cliqueBankValid bs=true) (hit : cliqueProjectedEnergy bs t=some r) :
    Feasible r↔Feasible (t,cliqueBankRows bs) := by
  let ps := cliqueProjectBank bs
  by_cases ok : ps.all cliqueProjectionCanCompile=true
  · have eq : (2*t+cliqueProjectionCompileShift ps,cliqueProjectionCompileRows ps)=r := by
      simpa [cliqueProjectedEnergy,ps,ok] using hit
    subst r
    rw [clique_bank_project_exact bs valid t]
    apply exists_congr
    intro a
    have read := clique_projection_bank_compile_exact ps a ok
    change energyCost a (cliqueProjectionCompileRows ps)≤((2*t+cliqueProjectionCompileShift ps:Int):ℚ)↔
      cliqueProjectionBankScore ps a≤2*t
    rw [← Int.cast_le (R:=ℚ)]
    push_cast
    constructor <;> intro paid <;> linarith
  · simp [cliqueProjectedEnergy,ps,ok] at hit

def aggregateProjectionBankReduce (bs : CliqueBank) (t : Int) : Option Energy :=
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  cliqueProjectedEnergy rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))

theorem aggregate_projection_bank_reduce_exact {bs : CliqueBank} {t : Int} {r : Energy}
    (valid : cliqueBankValid bs=true) (hit : aggregateProjectionBankReduce bs t=some r) :
    Feasible r↔Feasible (t,cliqueBankRows bs) := by
  let rs := cliquePeelRunWith cliqueSharpCanPeel bs
  have sub : rs.Sublist bs := clique_peel_iterate_with_sublist _ _ _
  have reply : cliqueProjectedEnergy rs (t-(cliqueBankFloor bs-cliqueBankFloor rs))=some r := hit
  exact (clique_projected_energy_exact (clique_bank_valid_sublist sub valid) reply).trans
    (clique_peel_iterate_with_exact cliqueSharpCanPeel clique_sharp_guard_sound bs bs.length t valid).symm

def aggregateProjectedReduce (e : Energy) : Option Energy :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs && cliqueBankValid bs then
    (aggregateProjectionBankReduce bs r.1).filter fun q=>decide (q.2.length<r.2.length)
  else none

theorem aggregate_projected_reduce_exact {e r : Energy} (hit : aggregateProjectedReduce e=some r) :
    Feasible r↔Feasible e := by
  let q := Budget.normalize e
  let bs := discoverCliqueBank q.2
  by_cases ok : (cliqueBankCheck q bs && cliqueBankValid bs)=true
  · have bits := Bool.and_eq_true_iff.mp ok
    have reply : (aggregateProjectionBankReduce bs q.1).filter (fun v=>decide (v.2.length<q.2.length))=some r := by
      simpa [aggregateProjectedReduce,q,bs,ok] using hit
    have raw := (Option.filter_eq_some_iff.mp reply).1
    exact (aggregate_projection_bank_reduce_exact bits.2 raw).trans ((clique_bank_check_exact bits.1).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateProjectedReduce,q,bs,ok] at hit

def projectedAggregateDecide (e : Energy) : Option Bool :=
  (aggregateProjectedReduce e).bind sharpUnifiedDecide

theorem projected_aggregate_decide_exact {e : Energy} {b : Bool} (hit : projectedAggregateDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateProjectedReduce e with
  | none => simp [projectedAggregateDecide,h] at hit
  | some r =>
    have reply : sharpUnifiedDecide r=some b := by simpa [projectedAggregateDecide,h] using hit
    exact (sharp_unified_decide_exact reply).trans (aggregate_projected_reduce_exact h)

#print axioms clique_projection_triangle_one_private
#print axioms clique_projection_bank_compile_exact
#print axioms clique_projected_energy_exact
#print axioms aggregate_projection_bank_reduce_exact
#print axioms aggregate_projected_reduce_exact
#print axioms projected_aggregate_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

