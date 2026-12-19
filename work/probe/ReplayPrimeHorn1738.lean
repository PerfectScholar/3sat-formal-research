import ResidualScopeGuardStarTriangleFreePacketHorn
import ReplayPairBucketRelative1737

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)
open Signatures (trace)
open CoordinateMasks (coordinates)

set_option maxHeartbeats 4600000
set_option maxRecDepth 29000

/-- Four affine readouts use consecutive leaf pairs and a shared,
consistently complemented hub. Each source coefficient sum is zero. -/
def signedCycle : Input := ⟨9,[
  ⟨[1,0,0,0,1,2,2,0,0],1⟩,
  ⟨[0,1,0,0,1,0,2,2,0],1⟩,
  ⟨[0,0,1,0,1,0,0,2,2],1⟩,
  ⟨[0,0,0,1,1,2,0,0,2],1⟩]⟩

private def interior (q : Input) : System :=
  let rows := coordinates q.width (trace q.width q.rows)
  Peel.trim q.width (Contract.reduce q.width rows (GuardImplicationTable.build (Contract.core rows)))

def cycleForms : System := [
  ⟨[0,0,0,0,2,1,1,0,0],2⟩,
  ⟨[0,0,0,0,2,0,1,1,0],2⟩,
  ⟨[0,0,0,0,2,0,0,1,1],2⟩,
  ⟨[0,0,0,0,2,1,0,0,1],2⟩]

private def emitted : CNF Nat := (compile cycleForms).getD []

def plain : Row := ⟨[2,1,1],2⟩
def flipped : Row := ⟨[1,2,1],2⟩

def hornConflict : System := [plain,⟨[1,0,0],2⟩,⟨[0,1,0],1⟩,⟨[0,0,1],2⟩]

theorem raw_existing_result (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

private def hornCheck (f : CNF Nat) : Bool :=
  f.all (fun c => Decidable.decide ((c.filter Prod.snd).length ≤ 1))

private theorem hornCheck_exact (f : CNF Nat) : hornCheck f = true ↔ f.IsHorn := by
  simp [hornCheck,CNF.IsHorn,Clause.IsHorn,List.all_eq_true]

theorem shared_flip_needed :
    ¬ emitted.IsHorn ∧ (PolarityChange.formula (fun i => i == 4) emitted).IsHorn := by
  have off : hornCheck emitted = false := by decide +kernel
  exact ⟨fun h => Bool.false_ne_true (off.symm.trans ((hornCheck_exact _).mpr h)),
    (hornCheck_exact _).mp (by decide +kernel)⟩

theorem horn_resolves : solveRows cycleForms = some true := by
  have width : Width 9 cycleForms := by simp [Width,cycleForms]
  have cap : cycleForms.all bounded = true := by decide +kernel
  have built : compile cycleForms = some emitted := by simp [compile,cap,emitted]
  have existsMask : ∃ m,∀ r ∈ cycleForms,MeetClosed 9 r m :=
    ⟨_,(compile_common_iff width built _).mp shared_flip_needed.2⟩
  obtain ⟨b,verdict⟩ := Option.isSome_iff_exists.mp ((solveRows_available width built).mpr existsMask)
  have zeroModel : cycleForms.all (fun r => value r (seed 9 (fun _ => false)) != 2) = true := by
    decide +kernel
  have yes : b = true := (solveRows_exact width verdict).mpr
    ⟨fun _ => false,fun r hr => bne_iff_ne.mp (List.all_eq_true.mp zeroModel r hr)⟩
  rwa [← yes]

private def smallMask (x y z : Bool) (i : Nat) : Bool := if i = 0 then x else if i = 1 then y else z

private def both : CNF Nat := localCNF plain ++ localCNF flipped

private theorem mask_refused : ∀ x y z : Bool,hornCheck (PolarityChange.formula (smallMask x y z) both) = false := by
  decide +kernel

theorem local_without_common :
    (PolarityChange.formula (fun i => i == 0) (localCNF plain)).IsHorn ∧
    (PolarityChange.formula (fun i => i == 1) (localCNF flipped)).IsHorn ∧
    ¬ Orientation.Renamable both := by
  refine ⟨(hornCheck_exact _).mp (by decide +kernel),(hornCheck_exact _).mp (by decide +kernel),?_⟩
  rintro ⟨m,hm⟩
  have used : both.all (fun c => c.all (fun l => Decidable.decide (l.1 < 3))) = true := by decide +kernel
  have same : PolarityChange.formula m both =
      PolarityChange.formula (smallMask (m 0) (m 1) (m 2)) both := by
    unfold PolarityChange.formula PolarityChange.row
    apply List.map_congr_left
    intro c hc
    apply List.map_congr_left
    intro l hl
    have h : l.1 < 3 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp used c hc) l hl)
    have cases : l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 := by omega
    rcases cases with e | e | e <;> simp [PolarityChange.lit,smallMask,e]
  have yes := (hornCheck_exact _).mpr hm
  rw [same,mask_refused] at yes
  contradiction

theorem incompatible_still_satisfiable : Peel.Accepts 3 [plain,flipped] := by
  refine ⟨fun _ => false,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> decide +kernel

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Replay
