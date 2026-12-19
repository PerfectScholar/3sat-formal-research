import ResidualLinearPacketSyndromeWedgeReadoutPair
import ResidualLinearPacketSyndromeWedgeReadoutPinSolve

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo fastTwo_same)
open AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "Mixed" => AffineClauseVolume.Query
local notation "Sat" => AffineClauseVolume.Satisfiable
local notation "collect" => CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
local notation "factorSolve" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve
local notation "factorExact" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_exact

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

def pairEquation (p : Pair) (b : Bool) : Eqn := ⟨[p.1,p.2],b⟩

def branchCNF (q : Mixed) (p : Pair) (b : Bool) : CNF Nat :=
  q.2 ++ AffineWidthTwo.asCNF (pairEquation p b :: q.1.map (merge p b))

private theorem narrow_branch {F : Equations} {p : Pair} (ok : Safe F p) (b : Bool) :
    AffineWidthTwo.Narrow (pairEquation p b :: F.map (merge p b)) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | tail
  · change 2 ≤ 2
    exact le_rfl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tail
    exact ok.2 r hr

theorem branch_pointwise {q : Mixed} {p : Pair} (ok : Safe q.1 p) (b : Bool) (a : Nat → Bool) :
    (branchCNF q p b).eval a = true ↔
      a p.1 + a p.2 = b ∧ q.1.Holds a ∧ q.2.eval a = true := by
  have relation : (pairEquation p b).Holds a ↔ a p.1 + a p.2 = b := by
    simp [pairEquation,AffineEquation.Holds]
  simp only [branchCNF,CNF.eval_append,Bool.and_eq_true,
    AffineWidthTwo.asCNF_exact (narrow_branch ok b),AffineSystem.Holds,List.forall_mem_cons,
    List.forall_mem_map,relation]
  exact ⟨fun ⟨rest,linked,eqs⟩ =>
    ⟨linked,fun e he => (merge_exact p ok.1 b e a linked).mp (eqs e he),rest⟩,
    fun ⟨linked,eqs,rest⟩ =>
      ⟨rest,linked,fun e he => (merge_exact p ok.1 b e a linked).mpr (eqs e he)⟩⟩

theorem branch_decides {q : Mixed} {p : Pair} (ok : Safe q.1 p)
    (fit : ∀ c ∈ q.2, c.length ≤ 2) (b : Bool) :
    TwoSAT.solve (branchCNF q p b) = true ↔
      ∃ a : Nat → Bool, a p.1 + a p.2 = b ∧ q.1.Holds a ∧ q.2.eval a = true := by
  have width : ∀ r ∈ branchCNF q p b, r.length ≤ 2 := by
    intro r hr
    exact (List.mem_append.mp hr).elim (fit r) (AffineWidthTwo.asCNF_width _ r)
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  exact exists_congr (branch_pointwise ok b)

def branchPair (q : Mixed) (p : Pair) : Bool :=
  fastTwo (branchCNF q p false) || fastTwo (branchCNF q p true)

theorem branchPair_exact {q : Mixed} {p : Pair} (ok : Safe q.1 p)
    (fit : ∀ c ∈ q.2, c.length ≤ 2) : branchPair q p = true ↔ Sat q := by
  simp only [branchPair,fastTwo_same,Bool.or_eq_true,branch_decides ok fit]
  constructor
  · rintro (⟨a,_,affine,cnf⟩ | ⟨a,_,affine,cnf⟩) <;> exact ⟨a,affine,cnf⟩
  · rintro ⟨a,affine,cnf⟩
    cases value : a p.1 + a p.2 with
    | false => exact Or.inl ⟨a,value,affine,cnf⟩
    | true => exact Or.inr ⟨a,value,affine,cnf⟩

def splitJudge (q : Mixed) : Option Bool :=
  if BinaryReadout.clauseCheck q.2 then (choose q.1).map (branchPair q) else none

theorem splitJudge_exact {q : Mixed} {b : Bool} (hit : splitJudge q = some b) :
    b = true ↔ Sat q := by
  unfold splitJudge at hit
  split at hit
  · rename_i fits
    cases selected : choose q.1 with
    | none => simp [selected] at hit
    | some p =>
      have same : branchPair q p = b := by simpa [selected] using hit
      rw [← same]
      exact branchPair_exact (choose_sound selected) ((BinaryReadout.clauseCheck_exact q.2).mp fits)
  · contradiction

theorem splitJudge_ready_iff {q p : Mixed} (hp : p ∈ Joint.packets q)
    (wide : ¬ AffineWidthTwo.Narrow p.1) (fit : ∀ c ∈ q.2, c.length ≤ 2) :
    (splitJudge p).isSome = true ↔ ∃ pair, Safe p.1 pair := by
  have width := (BinaryReadout.clauseCheck_exact p.2).mpr
    (fun c hc => fit c (Joint.packets_clause hp hc))
  simpa [splitJudge,width] using packet_choose_complete hp wide

def packetJudge (q : Mixed) : Option Bool :=
  (splitJudge q).orElse fun _ => ReadoutPin.packetJudge q

theorem packetJudge_exact {q : Mixed} {b : Bool} (hit : packetJudge q = some b) :
    b = true ↔ Sat q := by
  cases h : splitJudge q with
  | none => exact ReadoutPin.packetJudge_exact (by simpa [packetJudge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [packetJudge,h] using hit
    exact eq ▸ splitJudge_exact h

theorem packetJudge_retains {q : Mixed} {b : Bool} (prior : ReadoutPin.packetJudge q = some b) :
    packetJudge q = some b := by
  cases h : splitJudge q with
  | none => simpa [packetJudge,h] using prior
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr
      ((splitJudge_exact h).trans (ReadoutPin.packetJudge_exact prior).symm)
    simp [packetJudge,h,eq]


def direct (q : Mixed) : Option Bool := collect ((Joint.packets q).map packetJudge)

theorem direct_exact {q : Mixed} {b : Bool} (hit : direct q = some b) : b = true ↔ Sat q :=
  BinaryReadout.collect_packets_exact packetJudge_exact hit

theorem direct_retains {q : Mixed} {b : Bool} (prior : ReadoutPin.direct q = some b) :
    direct q = some b := BinaryReadout.collect_packets_retains packetJudge_retains prior

def mixedJudge (q : Mixed) : Option Bool := (direct q).orElse (fun _ => factorSolve q)

theorem mixedJudge_exact {q : Mixed} {b : Bool} (hit : mixedJudge q = some b) : b = true ↔ Sat q := by
  cases h : direct q with
  | none => exact factorExact (by simpa [mixedJudge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [mixedJudge,h] using hit
    exact eq ▸ direct_exact h

theorem mixedJudge_retains {q : Mixed} {b : Bool} (prior : ReadoutPin.mixedJudge q = some b) :
    mixedJudge q = some b := by
  cases h : ReadoutPin.direct q with
  | some a =>
    have eq : a = b := by simpa [ReadoutPin.mixedJudge,h] using prior
    simp [mixedJudge,direct_retains h,eq]
  | none =>
    have old : factorSolve q = some b := by simpa [ReadoutPin.mixedJudge,h] using prior
    cases next : direct q with
    | none => simpa [mixedJudge,next] using old
    | some a =>
      have eq : a = b := Bool.eq_iff_iff.mpr ((direct_exact next).trans (factorExact old).symm)
      simp [mixedJudge,next,eq]

def judge (s : State) : Option Bool := (CoverFour.judge s).orElse fun _ => mixedJudge (ComponentReadout.mixed s)

theorem judge_exact {s : State} (fixed : step s = s) {b : Bool} (hit : judge s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  cases h : CoverFour.judge s with
  | none => exact (mixedJudge_exact (by simpa [judge,h] using hit)).trans (ComponentReadout.mixed_exact s)
  | some a =>
    have eq : a = b := by simpa [judge,h] using hit
    exact eq ▸ CoverFour.judge_exact fixed h

def solve (s : State) : Option Bool := judge (CoverFour.fastClose s)

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  unfold solve at hit
  rw [CoverFour.fastClose_eq] at hit
  exact (judge_exact (close_fixed s) hit).trans (exists_congr (close_exact s))

theorem solve_retains {s : State} {b : Bool} (prior : ReadoutPin.solve s = some b) :
    solve s = some b := by
  let q := CoverFour.fastClose s
  change ReadoutPin.judge q = some b at prior
  change judge q = some b
  cases h : CoverFour.judge q with
  | none =>
    have old : ReadoutPin.mixedJudge (ComponentReadout.mixed q) = some b := by
      simpa [ReadoutPin.judge,h] using prior
    simpa [judge,h] using mixedJudge_retains old
  | some a =>
    have eq : a = b := by simpa [ReadoutPin.judge,h] using prior
    simp [judge,h,eq]

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair
