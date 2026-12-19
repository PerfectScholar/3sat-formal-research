import ResidualAffineCoverTwoCutsIterationInference

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (ask cell repeats ask_correct)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 2300000

def leftKey : Eqn := ⟨[0],true⟩
def pivot : Eqn := ⟨[2],true⟩
def targetKey : Eqn := ⟨[1],false⟩

def cascade (changed : Bool) : Query :=
  ([],[[pivot,leftKey,⟨[3],false⟩],
      [⟨[1],changed⟩,⟨[3],false⟩,⟨[0],false⟩],
      [pivot,⟨[0],false⟩,⟨[3],true⟩],
      [pivot,⟨[3],true⟩,leftKey]])

theorem cascade_has_model : AffineCoverLeaf.SAT (cascade false) := by
  refine ⟨fun v => v == 1,?_⟩
  simp [cascade,leftKey,pivot,AffineSystem.Holds,AffineEquation.Holds]

theorem first_and_second_disagree :
    [pivot,targetKey] ∉ (tick (seed (cascade false))).2 ∧
      [pivot,targetKey] ∈ (tick (tick (seed (cascade false)))).2 := by
  let root := cascade false
  have first : Certified root leftKey pivot := by
    have live : XORSAT.solve (cell root leftKey pivot).1 = true := by decide +kernel
    exact ⟨(XORSAT.solve_eq_true_iff _).mp live,by decide +kernel,by decide +kernel⟩
  have fired : [pivot,leftKey] ∈ learn root :=
    learned_exact.mpr ⟨leftKey,by decide +kernel,pivot,by decide +kernel,first,rfl⟩
  have live : XORSAT.solve (cell root targetKey pivot).1 = true := by decide +kernel
  exact second_round_from_one_certificate (by decide +kernel) (by decide +kernel) fired
    ((XORSAT.solve_eq_true_iff _).mp live) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cascade_target_at_fixpoint : [pivot,targetKey] ∈ (finish (cascade false)).2 :=
  saturated_contains_round (cascade false) 2 first_and_second_disagree.2

theorem changed_bit_prevents_target :
    ((cascade false).2.map fun d => d.map (fun e => e.vars)) =
      ((cascade true).2.map fun d => d.map (fun e => e.vars)) ∧
    [pivot,targetKey] ∉ (finish (cascade true)).2 := by
  refine ⟨rfl,?_⟩
  intro recorded
  have witness : AffineCoverLeaf.SAT (cell (cascade true) targetKey pivot) := by
    refine ⟨fun v => v == 2,?_⟩
    simp [cascade,leftKey,pivot,targetKey,cell,AffineCoverTwoCuts.cut,
      AffineSystem.Holds,AffineEquation.Holds]
  obtain ⟨a,on⟩ := witness
  obtain ⟨pivotOn,before⟩ := (AffineCoverTwoCuts.cut_exact
    (AffineCoverTwoCuts.cut (cascade true) targetKey) pivot a).mp on
  obtain ⟨targetOn,original⟩ := (AffineCoverTwoCuts.cut_exact (cascade true) targetKey a).mp before
  have still := (closed_exact (cascade true) a).mpr original
  have hit : AffineSystem.Holds [pivot,targetKey] a := by
    intro e used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact pivotOn
    · exact targetOn
  have included : [pivot,targetKey] ∈ (premise (finish (cascade true))).2 :=
    List.mem_append_right _ recorded
  exact still.2 _ included hit

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Controls

