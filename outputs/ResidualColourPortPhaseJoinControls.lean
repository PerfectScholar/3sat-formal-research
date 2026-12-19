import ResidualColourPortPhaseJoinCoverage
import ResidualColourPortPhaseJoinCost
import ResidualColourPortPhaseJoinArmControls

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin.Controls

set_option maxHeartbeats 70000

open EdgeCutFactor.Controls (discord)
open PortPhaseForce.Controls (ports)

attribute [local irreducible] PairQuotient.candidates in
theorem joined_candidate_ok : ports ∈ PairQuotient.candidates (PairQuotient.normalize joined) := by
  have first : ports.1 ∈ joined.1 := by decide
  have last : ports.2 ∈ joined.1 := by decide
  have forward : ports.1 < ports.2 := by decide
  have nonedge : adjacent joined ports.1 ports.2 = false := by decide
  have normalized : adjacent (PairQuotient.normalize joined) ports.1 ports.2 = false :=
    (PairQuotient.normalize_adjacent (g := joined) first last).trans nonedge
  exact (PairQuotient.mem_candidates (g := PairQuotient.normalize joined) (e := ports)).mpr
    ⟨first,last,forward,normalized⟩


attribute [local irreducible] solveGraph scan inspect PortPhaseForce.run in
theorem joined_accepts : solveGraph joined = some true :=
  @solve_graph_accepts_from_phase joined (PairQuotient.normalize joined) ports
    joined_no_learning joined_candidate_ok joined_accepts_same


attribute [local irreducible] EdgeCutFactor.solveGraph ColourDomain.HallPeel.solveGraph
open CanonicalResidual.BinaryTorsoPath.TwoCut.Early (both both_false_left)

private theorem table_step (q : PortPhaseForce.Cut) (s : Table) (r : List Nat) :
    advance q s r = (both s.1 (query (q,r) true),both s.2 (query (q,r) false)) :=
  Prod.ext (advance_at q s r true) (advance_at q s r false)

private theorem keeps_local {g : Graph} {b : Bool} (old : EdgeCutFactor.solveGraph g = some b) :
    localSolve g = some b := by
  cases found : ColourDomain.HallPeel.solveGraph g with
  | none => simpa [localSolve,found] using old
  | some a =>
    have equal : a = b := Bool.eq_iff_iff.mpr
      ((ColourDomain.HallPeel.solve_graph_exact found).trans (EdgeCutFactor.solve_graph_exact old).symm)
    simp [localSolve,found,equal]

private abbrev p : PortPhaseForce.Cut := (discord,ports)
private def leftArm : List Nat := [2,3]
private def rightArm : List Nat := [4,5,6]

private theorem left_diff_no : query (p,leftArm) false = some false := by
  exact keeps_local (beq_iff_eq.mp (PortPhaseForce.excluded_read
    (q := (TwoPortProjection.interior discord ports leftArm,ports))
    PortPhaseForce.Controls.discord_equal_part))

private theorem right_same_no : query (p,rightArm) true = some false := by
  exact keeps_local (beq_iff_eq.mp (PortPhaseForce.excluded_read
    (q := (TwoPortProjection.interior discord ports rightArm,ports))
    PortPhaseForce.Controls.discord_different_part))

private theorem left_same_live : query (p,leftArm) true ≠ some false := by
  intro misses
  let trial := PortPhaseForce.materialize ((TwoPortProjection.interior discord ports leftArm,ports),true)
  let paint (x : Nat) : Fin 3 := if x = 2 then 1 else if x = 3 then 2 else 0
  have checked : trial.2.all (fun e => paint e.1 != paint e.2) = true := by decide +kernel
  have model : Colourable trial 3 := by
    refine ⟨paint,fun x _ y _ e => ?_⟩
    rcases adjacent_iff.mp e with a | b
    · exact bne_iff_ne.mp (List.all_eq_true.mp checked (x,y) a)
    · exact (bne_iff_ne.mp (List.all_eq_true.mp checked (y,x) b)).symm
  exact Bool.false_ne_true ((local_solve_exact (g := trial) misses).mpr model)

private theorem two_arm_count {q : PortPhaseForce.Cut} {r s : List Nat}
    (initial : start q = (some true,some true))
    (firstLive : query (q,r) true ≠ some false) (firstNo : query (q,r) false = some false)
    (lastNo : query (q,s) true = some false) :
    measured q (start q) [r,s] = ((some false,some false),3) := by
  rw [initial]
  simp only [measured,table_step,firstNo,lastNo,charge,active]
  cases h : query (q,r) true with
  | none => rfl
  | some b =>
    cases b
    · exact (firstLive h).elim
    · rfl

private theorem discord_measured : inspectCount (discord,ports) = ((some false,some false),3) := by
  have init : start p = (some true,some true) := by decide +kernel
  unfold inspectCount
  rw [PortPhaseForce.Controls.discord_parts]
  exact two_arm_count init left_same_live left_diff_no right_same_no

theorem discord_pooled_refutes : atPair (discord,ports) = some false := by
  rw [atPair,← inspect_count_table,discord_measured]
  rfl

theorem discord_skips_one : (inspectCount (discord,ports)).2 = 3 := congrArg Prod.snd discord_measured

theorem guard_skips_all :
    (inspectCount (PairQuotient.addEdge discord (0,0),ports)).2 = 0 := by
  let cut : PortPhaseForce.Cut := (PairQuotient.addEdge discord (0,0),ports)
  have rejected : start cut = (some false,some false) := by decide +kernel
  change (measured cut (start cut) (TilePartialScan.parts (TwoPortProjection.Discovery.frame cut))).2 = 0
  rw [rejected,measured_no_calls]


end CanonicalResidual.ColourApexFold.PortPhaseJoin.Controls
