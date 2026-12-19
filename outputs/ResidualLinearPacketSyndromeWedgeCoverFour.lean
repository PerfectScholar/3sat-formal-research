import ResidualLinearPacketSyndromeWedgeCoverFourCount
import ResidualLinearPacketSyndromeWedgeAffineSourceNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2500000
set_option maxRecDepth 12500

def ban (w : Wedge) : XORSAT.System :=
  [Contraction.equation (xy w,false),Contraction.equation (xz w,false)]

theorem ban_exact (w : Wedge) (a : Potential) : (ban w).Holds a ↔ ¬ wedgeHolds w a := by
  rw [notWedge_iff]
  simp only [ban,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil, false_implies,
    implies_true,and_true,Contraction.equation,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,edgeBit]

def pairProbe (p : XORSAT.System × (Wedge × Wedge)) : Bool :=
  XORSAT.solve (ban p.2.1 ++ ban p.2.2 ++ p.1)

theorem pairProbe_exact (sys : XORSAT.System) (w v : Wedge) :
    pairProbe (sys,w,v) = true ↔
      ∃ a : Potential, sys.Holds a ∧ ¬ wedgeHolds w a ∧ ¬ wedgeHolds v a := by
  rw [pairProbe,XORSAT.solve_eq_true_iff]
  apply exists_congr
  intro a
  have join (s t : XORSAT.System) : AffineSystem.Holds (s++t) a ↔ s.Holds a ∧ t.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  simp only [join,ban_exact]
  tauto

def probeAt (p : XORSAT.System × List Wedge) (i j : Nat) : Bool :=
  pairProbe (p.1,p.2.getD i (0,0,0),p.2.getD j (0,0,0))

def overlaps (p : XORSAT.System × List Wedge) : Bool :=
  probeAt p 0 1 || probeAt p 0 2 || probeAt p 0 3 ||
    probeAt p 1 2 || probeAt p 1 3 || probeAt p 2 3

theorem overlaps_exact {sys : XORSAT.System} {ws : List Wedge} (len : ws.length = 4) :
    overlaps (sys,ws) = true ↔ ¬ ws.Pairwise (Separated sys) := by
  classical
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  simp only [overlaps,Bool.or_eq_true,probeAt,List.getD_cons_zero,List.getD_cons_succ,
    pairProbe_exact,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,and_true]
  have every (x y : Wedge) : (∃ a : Potential, sys.Holds a ∧ ¬ wedgeHolds x a ∧ ¬ wedgeHolds y a)
      ↔ ¬ Separated sys x y := by simp [Separated]
  simp only [every,forall_eq_or_imp,forall_eq]
  tauto

def judge (s : State) : Option Bool :=
  if XORSAT.solve (active s) then
    if s.2.2.length < 4 then some true
    else if s.2.2.length = 4 then some (overlaps (active s,s.2.2))
    else none
  else some false

theorem judge_exact {s : State} (fixed : step s = s) {b : Bool} (hit : judge s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  have full (w : Wedge) (hw : w ∈ s.2.2) (x y : Bool) :
      trial (active s) w x y = true := pending_full ((step_fixed_iff s).mp fixed w hw) x y
  change b = true ↔ HasModel (active s) s.2.2
  unfold judge at hit
  split at hit
  · rename_i sat
    split at hit
    · rename_i small
      cases hit
      exact ⟨fun _ => short_hasModel ((XORSAT.solve_eq_true_iff _).mp sat) small full,fun _ => rfl⟩
    · split at hit
      · rename_i four
        cases hit
        exact (overlaps_exact four).trans (four_hasModel_iff four full).symm
      · simp at hit
  · rename_i unsat
    cases hit
    exact ⟨fun bad => Bool.noConfusion bad,
      fun ⟨a,ha⟩ => False.elim (unsat ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha.1⟩))⟩

def run : Nat → State → State
  | 0,s => s
  | n+1,s =>
    let t := step s
    if t.2.2.length = s.2.2.length then s else run n t

theorem run_eq_iterate (n : Nat) (s : State) : run n s = (step^[n]) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (if (step s).2.2.length = s.2.2.length then s else run n (step s)) = _
    split
    · rename_i same
      have stable : step s = s := by
        by_contra openStep
        have strict := step_decreases openStep
        omega
      have hold (i : Nat) : (step^[i]) s = s := by
        induction i with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply',hj,stable]
      exact (hold _).symm
    · rw [Function.iterate_succ_apply]
      exact ih _

def fastClose (s : State) : State := run s.2.2.length s

theorem fastClose_eq (s : State) : fastClose s = close s := run_eq_iterate _ _

def solve (s : State) : Option Bool := judge (fastClose s)

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  unfold solve at hit
  rw [fastClose_eq] at hit
  exact (judge_exact (close_fixed s) hit).trans (exists_congr (close_exact s))

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour
