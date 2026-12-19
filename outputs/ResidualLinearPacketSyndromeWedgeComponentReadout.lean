import ResidualLinearPacketSyndromeWedgeCoverFour
import ResidualAffinePhaseMaskJointFactors

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple (normalEdge)

local notation "jointSolve" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve
local notation "jointSolveExact" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve_exact

set_option maxHeartbeats 2600000
set_option maxRecDepth 12500

def sourceName (v : Nat) : Nat := 2*v

def rawPort (e : Edge) : Nat := NAE.codeName (.inr e)

def readoutName (e : Edge) : Nat := rawPort (normalEdge e)

theorem shared_iff (e f : Edge) : readoutName e = readoutName f ↔ normalEdge e = normalEdge f := by
  constructor
  · intro h
    exact Sum.inr.inj (NAE.code_injective h)
  · intro h
    exact congrArg rawPort h

private theorem canonical_bit (a : Potential) (e : Edge) : edgeBit a (normalEdge e) = edgeBit a e := by
  unfold normalEdge
  split
  · rfl
  · exact Bool.xor_comm _ _

def ports (ws : List Wedge) : List Edge :=
  (ws.flatMap (fun w => [normalEdge (xy w),normalEdge (xz w)])).dedup

theorem ports_nodup (ws : List Wedge) : (ports ws).Nodup := List.nodup_dedup _

theorem ports_xy {ws : List Wedge} {w : Wedge} (hw : w ∈ ws) : normalEdge (xy w) ∈ ports ws :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_self⟩)

theorem ports_xz {ws : List Wedge} {w : Wedge} (hw : w ∈ ws) : normalEdge (xz w) ∈ ports ws :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_of_mem _ List.mem_cons_self⟩)

def renameEquation (e : Eqn) : Eqn := ⟨e.vars.map sourceName,e.rhs⟩

def link (e : Edge) : Eqn := ⟨[rawPort e,sourceName e.1,sourceName e.2],false⟩

def readoutClause (w : Wedge) : Clause Nat :=
  [(readoutName (xy w),true),(readoutName (xz w),true)]

def mixed (s : State) : AffineClauseVolume.Query :=
  ((active s).map renameEquation ++ (ports s.2.2).map link,(s.2.2.map readoutClause).dedup)

theorem mixed_rows_nodup (s : State) : (mixed s).2.Nodup := List.nodup_dedup _

def decode (b : Potential) : Potential := fun v => b (sourceName v)

def embed (a : Potential) : Potential :=
  fun v => if v % 2 = 0 then a (v / 2) else edgeBit a (Nat.unpair (v / 2))

theorem embed_source (a : Potential) (v : Nat) : embed a (sourceName v) = a v := by
  have even : (2*v)%2 = 0 := by omega
  have halves : (2*v)/2 = v := by omega
  simp [embed,sourceName,even,halves]

theorem embed_port (a : Potential) (e : Edge) : embed a (rawPort e) = edgeBit a e := by
  have halves : (2*Nat.pair e.1 e.2+1)/2 = Nat.pair e.1 e.2 := by omega
  simp [embed,rawPort,NAE.codeName,halves,Nat.unpair_pair]

private theorem decode_embed (a : Potential) : decode (embed a) = a := funext (embed_source a)

theorem rename_exact (e : Eqn) (b : Potential) :
    (renameEquation e).Holds b ↔ e.Holds (decode b) := by
  simp only [renameEquation,AffineEquation.Holds,List.map_map,Function.comp_def]
  rfl

theorem link_exact (e : Edge) (b : Potential) :
    (link e).Holds b ↔ b (rawPort e) = edgeBit (decode b) e := by
  simp only [link,decode,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,edgeBit]
  cases b (rawPort e) <;> cases b (sourceName e.1) <;> cases b (sourceName e.2) <;> decide

theorem readout_value {s : State} {b : Potential} (base : (mixed s).1.Holds b) {w : Wedge}
    (hw : w ∈ s.2.2) :
    (readoutClause w).eval b = true ↔ wedgeHolds w (decode b) := by
  have field (e : Edge) (used : normalEdge e ∈ ports s.2.2) :
      b (readoutName e) = edgeBit (decode b) e :=
    ((link_exact _ _).mp (base _ (List.mem_append_right _ (List.mem_map_of_mem used)))).trans
      (canonical_bit (decode b) e)
  have first := field (xy w) (ports_xy hw)
  have second := field (xz w) (ports_xz hw)
  simp only [readoutClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,beq_true,Bool.or_false,
    Bool.or_eq_true,first,second]
  rfl

theorem decode_mixed {s : State} {b : Potential} (base : (mixed s).1.Holds b) :
    Fulfills s (decode b) ↔ (mixed s).2.eval b = true := by
  have ambient : (active s).Holds (decode b) :=
    fun e he => (rename_exact e b).mp (base _ (List.mem_append_left _ (List.mem_map_of_mem he)))
  constructor
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    exact (readout_value base hw).mpr (good.2 w hw)
  · intro good
    refine ⟨ambient,fun w hw => (readout_value base hw).mp ?_⟩
    exact (CNF.eval_eq_true_iff ..).mp good _ (List.mem_dedup.mpr (List.mem_map_of_mem hw))

theorem embed_board {s : State} {a : Potential} (base : (active s).Holds a) :
    (mixed s).1.Holds (embed a) := by
  intro e he
  rcases List.mem_append.mp he with left | right
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
    apply (rename_exact _ _).mpr
    simpa only [decode_embed] using base r hr
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp right
    exact (link_exact _ _).mpr (by rw [embed_port,decode_embed])

theorem mixed_exact (s : State) :
    AffineClauseVolume.Satisfiable (mixed s) ↔ ∃ a, Fulfills s a := by
  constructor
  · rintro ⟨b,eqs,clauses⟩
    exact ⟨decode b,(decode_mixed eqs).mpr clauses⟩
  · rintro ⟨a,good⟩
    have base := embed_board good.1
    exact ⟨embed a,base,(decode_mixed base).mp (by simpa only [decode_embed] using good)⟩

def readoutJudge (s : State) : Option Bool := jointSolve (mixed s)

theorem readoutJudge_exact {s : State} {b : Bool} (hit : readoutJudge s = some b) :
    b = true ↔ ∃ a, Fulfills s a :=
  (jointSolveExact hit).trans (mixed_exact s)

def judge (s : State) : Option Bool := (CoverFour.judge s).orElse (fun _ => readoutJudge s)

theorem judge_exact {s : State} (fixed : step s = s) {b : Bool} (hit : judge s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  cases h : CoverFour.judge s with
  | none => exact readoutJudge_exact (by simpa [judge,h] using hit)
  | some a =>
    have eq : a = b := by simpa [judge,h] using hit
    exact eq ▸ CoverFour.judge_exact fixed h

def solve (s : State) : Option Bool := judge (CoverFour.fastClose s)

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  unfold solve at hit
  rw [CoverFour.fastClose_eq] at hit
  exact (judge_exact (close_fixed s) hit).trans (exists_congr (close_exact s))

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout
