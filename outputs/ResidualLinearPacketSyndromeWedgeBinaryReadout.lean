import ResidualLinearPacketSyndromeWedgeBinaryReadoutWidth
import ResidualLinearPacketSyndromeWedgeComponentReadout

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "Mixed" => AffineClauseVolume.Query
local notation "Sat" => AffineClauseVolume.Satisfiable
local notation "countJudge" => AffineClauseVolume.BoundedOverlap.solve
local notation "collect" => CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
local notation "oldFactorSolve" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve
local notation "oldFactorExact" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_exact

set_option maxHeartbeats 3200000
set_option maxRecDepth 14400

def widthCheck (F : Equations) : Bool := F.all fun e => decide (e.vars.length ≤ 2)

theorem widthCheck_exact (F : Equations) : widthCheck F = true ↔ AffineWidthTwo.Narrow F := by
  simp [widthCheck,AffineWidthTwo.Narrow,List.all_eq_true]

def clauseCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 2)

theorem clauseCheck_exact (f : CNF Nat) : clauseCheck f = true ↔ ∀ c ∈ f, c.length ≤ 2 := by
  simp [clauseCheck,List.all_eq_true]

def binaryJudge (p : Mixed) : Option Bool :=
  if widthCheck p.1 && clauseCheck p.2 then some (TwoSAT.solve (p.2 ++ AffineWidthTwo.asCNF p.1)) else none

theorem binaryJudge_exact {p : Mixed} {b : Bool} (hit : binaryJudge p = some b) : b = true ↔ Sat p := by
  unfold binaryJudge at hit
  split at hit
  · rename_i good
    cases hit
    obtain ⟨width,clauses⟩ := Bool.and_eq_true_iff.mp good
    have narrow := (widthCheck_exact p.1).mp width
    have fit : ∀ r ∈ p.2 ++ AffineWidthTwo.asCNF p.1, r.length ≤ 2 := by
      intro r hr
      exact (List.mem_append.mp hr).elim ((clauseCheck_exact p.2).mp clauses r)
        (AffineWidthTwo.asCNF_width _ r)
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right fit]
    simp only [CNF.Satisfiable,AffineClauseVolume.Satisfiable,CNF.eval_append,
      Bool.and_eq_true,AffineWidthTwo.asCNF_exact narrow]
    exact exists_congr fun a => and_comm
  · contradiction

theorem binaryJudge_ready_iff {q p : Mixed} (hp : p ∈ Joint.packets q)
    (clauses : ∀ c ∈ q.2, c.length ≤ 2) :
    (binaryJudge p).isSome = true ↔ (AffineWidthTwo.replace p.1).isSome = true := by
  have fit : clauseCheck p.2 = true :=
    (clauseCheck_exact p.2).mpr (fun r hr => clauses r (Joint.packets_clause hp hr))
  have h : (binaryJudge p).isSome = true ↔ widthCheck p.1 = true := by
    unfold binaryJudge
    simp only [fit,Bool.and_true]
    cases widthCheck p.1 <;> simp
  exact h.trans ((widthCheck_exact _).trans (packet_width_exact hp))

def packetJudge (p : Mixed) : Option Bool := (binaryJudge p).orElse fun _ => countJudge p

theorem packetJudge_exact {p : Mixed} {b : Bool} (hit : packetJudge p = some b) : b = true ↔ Sat p := by
  cases h : binaryJudge p with
  | none => exact AffineClauseVolume.BoundedOverlap.solve_exact (by simpa [packetJudge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [packetJudge,h] using hit
    exact eq ▸ binaryJudge_exact h

theorem packetJudge_retains {p : Mixed} {b : Bool} (prior : countJudge p = some b) :
    packetJudge p = some b := by
  cases h : binaryJudge p with
  | none => simpa [packetJudge,h] using prior
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((binaryJudge_exact h).trans
      (AffineClauseVolume.BoundedOverlap.solve_exact prior).symm)
    simp [packetJudge,h,same]

private theorem collect_false (xs : List (Option Bool)) : collect xs = some false ↔ some false ∈ xs := by
  have seen : xs.any (· == some false) = true ↔ some false ∈ xs := by
    simp [List.any_eq_true]
  by_cases h : xs.any (· == some false) = true
  · simp [CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect,h,seen.mp h]
  · have notSeen := mt seen.mpr h
    by_cases clean : xs.all (· == some true) = true <;>
      simp [CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect,h,clean,notSeen]

private theorem collect_true (xs : List (Option Bool)) :
    collect xs = some true ↔ ∀ a ∈ xs, a = some true := by
  have clean : xs.all (· == some true) = true ↔ ∀ a ∈ xs, a = some true := by
    simp [List.all_eq_true]
  by_cases h : xs.any (· == some false) = true
  · obtain ⟨a,used,eq⟩ := List.any_eq_true.mp h
    have notAll : ¬ ∀ a' ∈ xs, a' = some true := fun all => by
      have effect := all a used
      simp [effect] at eq
    simp [CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect,h,notAll]
  · by_cases ok : xs.all (· == some true) = true <;>
      simp [CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect,h,ok,← clean]

theorem collect_packets_exact {q : Mixed} {inspect : Mixed → Option Bool}
    (sound : ∀ {p : Mixed} {b : Bool}, inspect p = some b → (b = true ↔ Sat p))
    {b : Bool} (hit : collect ((Joint.packets q).map inspect) = some b) :
    b = true ↔ Sat q := by
  cases b
  · obtain ⟨p,hp,bad⟩ := List.mem_map.mp ((collect_false _).mp hit)
    refine ⟨fun no => Bool.noConfusion no,fun sat => ?_⟩
    exact (sound bad).mpr ((Joint.packets_sat q).mp sat p hp)
  · refine ⟨fun _ => (Joint.packets_sat q).mpr ?_,fun _ => rfl⟩
    intro p hp
    have ready := (collect_true _).mp hit _ (List.mem_map_of_mem (f := inspect) hp)
    exact (sound ready).mp rfl

theorem collect_packets_retains {q : Mixed} {before after : Mixed → Option Bool}
    (extendsVerdict : ∀ {p : Mixed} {b : Bool}, before p = some b → after p = some b)
    {b : Bool} (prior : collect ((Joint.packets q).map before) = some b) :
    collect ((Joint.packets q).map after) = some b := by
  cases b
  · obtain ⟨p,hp,miss⟩ := List.mem_map.mp ((collect_false _).mp prior)
    exact (collect_false _).mpr (List.mem_map.mpr ⟨p,hp,extendsVerdict miss⟩)
  · apply (collect_true _).mpr
    intro bit hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact extendsVerdict ((collect_true _).mp prior _ (List.mem_map_of_mem (f := before) hp))

def direct (q : Mixed) : Option Bool := collect ((Joint.packets q).map packetJudge)

theorem direct_exact {q : Mixed} {b : Bool} (hit : direct q = some b) : b = true ↔ Sat q :=
  collect_packets_exact packetJudge_exact hit

theorem direct_retains {q : Mixed} {b : Bool} (prior : Joint.direct q = some b) : direct q = some b :=
  collect_packets_retains packetJudge_retains prior

theorem direct_ready (q : Mixed) (width : ∀ c ∈ q.2, c.length ≤ 2)
    (localReady : ∀ p ∈ Joint.packets q,
      (AffineWidthTwo.replace p.1).isSome = true ∨ (countJudge p).isSome = true) :
    (direct q).isSome = true := by
  have blockReady (p : Mixed) (hp : p ∈ Joint.packets q) :
      (packetJudge p).isSome = true := by
    rcases localReady p hp with narrow | counted
    · have h := (binaryJudge_ready_iff hp width).mpr narrow
      cases b : binaryJudge p <;> simp_all [packetJudge]
    · cases b : binaryJudge p <;> simp_all [packetJudge]
  let answers := (Joint.packets q).map packetJudge
  change (collect answers).isSome = true
  by_cases conflict : some false ∈ answers
  · rw [(collect_false answers).mpr conflict]
    rfl
  · have every : ∀ a ∈ answers, a = some true := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      have seen := blockReady p hp
      cases hit : packetJudge p with
      | none => simp [hit] at seen
      | some b =>
        cases b
        · exact (conflict (hit ▸ ha)).elim
        · rfl
    rw [(collect_true answers).mpr every]
    rfl

theorem direct_ready_of_free (q : Mixed) (width : ∀ c ∈ q.2, c.length ≤ 2)
    (free : ∀ a : Nat → Bool, (observed q).1.Holds a) : (direct q).isSome = true := by
  have equivalent : AffineWidthTwo.Equivalent (Readout.board (observed q).1) [] :=
    fun a => ⟨fun _ => by simp [AffineSystem.Holds],
      fun _ => (Readout.board_exact _ a).mpr (free a)⟩
  have canReplace := (AffineWidthTwo.replace_complete (Readout.board (observed q).1)).mpr
    ⟨[],by simp [AffineWidthTwo.Narrow],equivalent⟩
  have readoutNarrow : AffineWidthTwo.Narrow (Readout.board (observed q).1) :=
    (subboard_width_exact (fun _ h => h)).mpr canReplace
  apply direct_ready q width
  intro p hp
  exact Or.inl ((packet_width_exact hp).mp (fun e he => readoutNarrow e (packet_affine_subboard hp he)))

def mixedJudge (q : Mixed) : Option Bool := (direct q).orElse fun _ => oldFactorSolve q

theorem mixedJudge_exact {q : Mixed} {b : Bool} (hit : mixedJudge q = some b) : b = true ↔ Sat q := by
  cases h : direct q with
  | none => exact oldFactorExact (by simpa [mixedJudge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [mixedJudge,h] using hit
    exact eq ▸ direct_exact h

theorem mixedJudge_retains {q : Mixed} {b : Bool} (prior : Joint.solve q = some b) : mixedJudge q = some b := by
  cases h : Joint.direct q with
  | some a =>
    have eq : a = b := by simpa [Joint.solve,h] using prior
    simp [mixedJudge,direct_retains h,eq]
  | none =>
    have old : oldFactorSolve q = some b := by simpa [Joint.solve,h] using prior
    cases next : direct q with
    | none => simpa [mixedJudge,next] using old
    | some a =>
      have eq : a = b := Bool.eq_iff_iff.mpr ((direct_exact next).trans (oldFactorExact old).symm)
      simp [mixedJudge,next,eq]

def judge (s : State) : Option Bool :=
  (CoverFour.judge s).orElse fun _ => mixedJudge (ComponentReadout.mixed s)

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

theorem solve_retains {s : State} {b : Bool} (prior : ComponentReadout.solve s = some b) : solve s = some b := by
  let q := CoverFour.fastClose s
  change ComponentReadout.judge q = some b at prior
  change judge q = some b
  cases h : CoverFour.judge q with
  | none =>
    have old : Joint.solve (ComponentReadout.mixed q) = some b := by
      simpa [ComponentReadout.judge,ComponentReadout.readoutJudge,h] using prior
    simpa [judge,h] using mixedJudge_retains old
  | some a =>
    have eq : a = b := by simpa [ComponentReadout.judge,h] using prior
    simp [judge,h,eq]

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout
