import ResidualLinearPacketSyndromeWedgeReadoutPin
import ResidualLinearPacketSyndromeWedgeBinaryReadout
import ResidualSameScopeBinaryClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo fastTwo_same)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "Mixed" => AffineClauseVolume.Query
local notation "Sat" => AffineClauseVolume.Satisfiable
local notation "countJudge" => AffineClauseVolume.BoundedOverlap.solve
local notation "collect" => CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
local notation "factorSolve" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve
local notation "factorExact" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_exact

set_option maxHeartbeats 3200000
set_option maxRecDepth 14400

def branchCNF (p : Mixed) (v : Nat) (b : Bool) : CNF Nat :=
  [(v,b)] :: (p.2 ++ AffineWidthTwo.asCNF (p.1.map (strip v b)))

private theorem narrow_strip {F : AffineRows.Equations} {v : Nat} (ok : Safe F v) (b : Bool) :
    AffineWidthTwo.Narrow (F.map (strip v b)) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact ok r hr

theorem branch_pointwise {p : Mixed} {v : Nat} (ok : Safe p.1 v) (b : Bool) (a : Nat → Bool) :
    (branchCNF p v b).eval a = true ↔ a v = b ∧ p.1.Holds a ∧ p.2.eval a = true := by
  have pinValue : Clause.eval a [(v,b)] = true ↔ a v = b := by
    simp [Clause.eval_cons,Literal.eval]
  simp only [branchCNF,CNF.eval_cons,Bool.and_eq_true,pinValue,CNF.eval_append,
    AffineWidthTwo.asCNF_exact (narrow_strip ok b),AffineSystem.Holds,List.forall_mem_map]
  exact ⟨fun ⟨pin,rest,eqs⟩ => ⟨pin,fun e he => (strip_exact v b e a pin).mp (eqs e he),rest⟩,
    fun ⟨pin,eqs,rest⟩ => ⟨pin,rest,fun e he => (strip_exact v b e a pin).mpr (eqs e he)⟩⟩

theorem branch_decides {p : Mixed} {v : Nat} (ok : Safe p.1 v)
    (fit : ∀ c ∈ p.2, c.length ≤ 2) (b : Bool) :
    TwoSAT.solve (branchCNF p v b) = true ↔
      ∃ a : Nat → Bool, a v = b ∧ p.1.Holds a ∧ p.2.eval a = true := by
  have width : ∀ r ∈ branchCNF p v b, r.length ≤ 2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · change 1 ≤ 2
      decide
    · exact (List.mem_append.mp tail).elim (fit r) (AffineWidthTwo.asCNF_width _ r)
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  exact exists_congr (branch_pointwise ok b)

def branchPair (p : Mixed) (v : Nat) : Bool :=
  fastTwo (branchCNF p v false) || fastTwo (branchCNF p v true)

theorem branchPair_exact {p : Mixed} {v : Nat} (ok : Safe p.1 v)
    (fit : ∀ c ∈ p.2, c.length ≤ 2) : branchPair p v = true ↔ Sat p := by
  simp only [branchPair,fastTwo_same,Bool.or_eq_true,branch_decides ok fit]
  constructor
  · rintro (⟨a,_,affine,cnf⟩ | ⟨a,_,affine,cnf⟩) <;> exact ⟨a,affine,cnf⟩
  · rintro ⟨a,affine,cnf⟩
    cases value : a v with
    | false => exact Or.inl ⟨a,value,affine,cnf⟩
    | true => exact Or.inr ⟨a,value,affine,cnf⟩

def splitJudge (p : Mixed) : Option Bool :=
  if BinaryReadout.clauseCheck p.2 then (choose p.1).map (branchPair p) else none

theorem splitJudge_exact {p : Mixed} {b : Bool} (hit : splitJudge p = some b) :
    b = true ↔ Sat p := by
  unfold splitJudge at hit
  split at hit
  · rename_i fits
    cases selected : choose p.1 with
    | none => simp [selected] at hit
    | some v =>
      have same : branchPair p v = b := by simpa [selected] using hit
      rw [← same]
      exact branchPair_exact (choose_sound selected) ((BinaryReadout.clauseCheck_exact p.2).mp fits)
  · contradiction

theorem splitJudge_ready_iff {q p : Mixed} (hp : p ∈ Joint.packets q)
    (wide : ¬ AffineWidthTwo.Narrow p.1) (fit : ∀ c ∈ q.2, c.length ≤ 2) :
    (splitJudge p).isSome = true ↔ ∃ v, Safe p.1 v := by
  have width := (BinaryReadout.clauseCheck_exact p.2).mpr
    (fun c hc => fit c (Joint.packets_clause hp hc))
  simpa [splitJudge,width] using packet_choose_complete hp wide

def packetJudge (p : Mixed) : Option Bool :=
  (BinaryReadout.binaryJudge p).orElse fun _ => (splitJudge p).orElse (fun _ => countJudge p)

theorem packetJudge_exact {p : Mixed} {b : Bool} (hit : packetJudge p = some b) :
    b = true ↔ Sat p := by
  cases direct : BinaryReadout.binaryJudge p with
  | none =>
    cases h : splitJudge p with
    | none => exact AffineClauseVolume.BoundedOverlap.solve_exact (by simpa [packetJudge,direct,h] using hit)
    | some a =>
      have same : a = b := by simpa [packetJudge,direct,h] using hit
      exact same ▸ splitJudge_exact h
  | some a =>
    have same : a = b := by simpa [packetJudge,direct] using hit
    exact same ▸ BinaryReadout.binaryJudge_exact direct

theorem packetJudge_retains {p : Mixed} {b : Bool} (prior : BinaryReadout.packetJudge p = some b) :
    packetJudge p = some b := by
  cases first : BinaryReadout.binaryJudge p with
  | some a => simpa [packetJudge,first] using (show some a = some b by simpa [BinaryReadout.packetJudge,first] using prior)
  | none =>
    have counted : countJudge p = some b := by simpa [BinaryReadout.packetJudge,first] using prior
    cases split : splitJudge p with
    | none => simpa [packetJudge,first,split] using counted
    | some a =>
      have same : a = b := Bool.eq_iff_iff.mpr
        ((splitJudge_exact split).trans (AffineClauseVolume.BoundedOverlap.solve_exact counted).symm)
      simp [packetJudge,first,split,same]

def direct (q : Mixed) : Option Bool := collect ((Joint.packets q).map packetJudge)

theorem direct_exact {q : Mixed} {b : Bool} (hit : direct q = some b) : b = true ↔ Sat q :=
  BinaryReadout.collect_packets_exact packetJudge_exact hit

theorem direct_retains {q : Mixed} {b : Bool} (prior : BinaryReadout.direct q = some b) :
    direct q = some b := BinaryReadout.collect_packets_retains packetJudge_retains prior

def mixedJudge (q : Mixed) : Option Bool := (direct q).orElse (fun _ => factorSolve q)

theorem mixedJudge_exact {q : Mixed} {b : Bool} (hit : mixedJudge q = some b) : b = true ↔ Sat q := by
  cases h : direct q with
  | none => exact factorExact (by simpa [mixedJudge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [mixedJudge,h] using hit
    exact eq ▸ direct_exact h

theorem mixedJudge_retains {q : Mixed} {b : Bool} (prior : BinaryReadout.mixedJudge q = some b) :
    mixedJudge q = some b := by
  cases h : BinaryReadout.direct q with
  | some a =>
    have eq : a = b := by simpa [BinaryReadout.mixedJudge,h] using prior
    simp [mixedJudge,direct_retains h,eq]
  | none =>
    have old : factorSolve q = some b := by simpa [BinaryReadout.mixedJudge,h] using prior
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

theorem solve_retains {s : State} {b : Bool} (prior : BinaryReadout.solve s = some b) :
    solve s = some b := by
  let q := CoverFour.fastClose s
  change BinaryReadout.judge q = some b at prior
  change judge q = some b
  cases h : CoverFour.judge q with
  | none =>
    have old : BinaryReadout.mixedJudge (ComponentReadout.mixed q) = some b := by
      simpa [BinaryReadout.judge,h] using prior
    simpa [judge,h] using mixedJudge_retains old
  | some a =>
    have eq : a = b := by simpa [BinaryReadout.judge,h] using prior
    simp [judge,h,eq]

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin
