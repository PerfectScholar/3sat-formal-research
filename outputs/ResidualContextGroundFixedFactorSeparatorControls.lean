import ResidualContextGroundFixedFactorSeparator
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactorControls

/-! An unforced connector exposes separate local selector choices only after conditioning. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open PinSummary.ExteriorScope
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
attribute [local irreducible] UnitGround.learn GuardImplicationTable.build Factor.ground Raw.decode tryAt scan
  Factor.collect side

def links (changed : Bool) : CNF Nat := [[(40,true),(0,false)],[(40,false),(20,changed)]]

def frame (changed : Bool) : CNF Nat :=
  Factor.Control.frameAt 0 true ++ Factor.Control.frameAt 20 true ++ links changed

def formula (changed : Bool) : CNF Nat := AffineScopedImage.reify Factor.Control.gates (frame changed)

def decoded (changed : Bool) : Mixed := ((AffineScopedImage.repeated Factor.Control.gates).dedup,frame changed)

def atGuard (changed : Bool) : Query := (decoded changed,40)

private theorem binary_frame (changed : Bool) : ProjectedPins.Binary (frame changed) := by
  have thin : (frame changed).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases changed <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)

theorem raw_width (changed : Bool) : ∀ r ∈ formula changed,r.length ≤ 3 := by
  have thin : (formula changed).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases changed <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)

private theorem decoded_raw (changed : Bool) : Raw.decode (formula changed) = decoded changed :=
  Raw.decode_reify _ _ (binary_frame changed)

private def samples (changed : Bool) : List Names :=
  if changed then [[2,4,6,22,24,26],[0,1,3,4,6,7,8,9,10,20,21,23,24,26,27,28,29,30,40],[0,1,2,5,8,10,20,21,22,25,28,30,40]]
  else [[2,4,6,22,24,26],[0,1,3,4,6,7,8,9,10,23,24,26,27,28,29,30,40],[2,5,8,10,20,21,22,25,28,30]]

private def agrees (changed : Bool) (l : Lit) : Bool :=
  (samples changed).all (fun w => w.contains l.1 == l.2)

private theorem valid_samples (changed : Bool) :
    (samples changed).all (fun w => (frame changed).eval w.contains) = true := by
  cases changed <;> decide +kernel

private theorem no_survivor (changed : Bool) :
    (GuardImplicationTable.vertices (frame changed)).filter (agrees changed) = [] := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

theorem no_ordinary_pin (changed : Bool) : Factor.learned (decoded changed) = [] := by
  have same : (frame changed).filter AffineBinaryAbsorption.binary = frame changed :=
    List.filter_eq_self.mpr fun r used => decide_eq_true (binary_frame changed r used)
  change UnitGround.learn ((frame changed).filter AffineBinaryAbsorption.binary) = _
  rw [same]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  obtain ⟨name,learned⟩ := (UnitGround.learn_exact (binary_frame changed) l).mp hl
  have agreesAll : agrees changed l = true := List.all_eq_true.mpr fun w hw =>
    beq_iff_eq.mpr (learned w.contains (List.all_eq_true.mp (valid_samples changed) w hw))
  have survived := List.mem_filter.mpr
    ⟨(GuardImplicationTable.vertices_mem (frame changed) l).mpr name,agreesAll⟩
  exact List.not_mem_nil ((no_survivor changed) ▸ survived)

private theorem empty_rewrite (changed : Bool) : ContextGround.rewrite (decoded changed) [] = decoded changed := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem prepared (changed : Bool) : Factor.ground (Raw.decode (formula changed)) = decoded changed := by
  rw [decoded_raw,Factor.ground,no_ordinary_pin,empty_rewrite]

theorem unforced_separator_disconnects (changed : Bool) :
    (Factor.scopes (decoded changed)).length = 1 ∧ (scopes (atGuard changed)).length = 2 := by
  cases changed <;> decide +kernel

theorem separator_pin_does_not_ground_affine (changed b : Bool) :
    (groundPin 40 b (decoded changed)).1 = (decoded changed).1 := by
  cases changed <;> cases b <;> apply beq_iff_eq.mp <;> decide +kernel

private def testPivot (p : Mixed) (v : Nat) : Bool :=
  p.1.all fun e => Decidable.decide (e.vars.length ≤ 2) ||
    (Decidable.decide (e.vars.length ≤ 3) && e.vars.contains v)

private theorem pivot_of_test {p : Mixed} {v : Nat} (h : testPivot p v = true) : CommonPivot p v := by
  intro e he
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h e he) with small | pivot
  · exact .inl (of_decide_eq_true small)
  · exact .inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp pivot).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp pivot).2⟩

theorem covered_packets (changed : Bool) :
    ∀ p ∈ packets (atGuard changed), ProjectedPins.Binary p.2 ∧ ∃ v, CommonPivot p v := by
  have checked : (packets (atGuard changed)).all (fun p =>
      p.2.all (fun r => Decidable.decide (r.length ≤ 2)) && (testPivot p 1 || testPivot p 21)) = true := by
    cases changed <;> decide +kernel
  intro p hp
  obtain ⟨thin,choice⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)
  refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr),?_⟩
  exact (Bool.or_eq_true_iff.mp choice).elim (fun h => ⟨1,pivot_of_test h⟩) (fun h => ⟨21,pivot_of_test h⟩)

private def shift (n : Nat) (f : CNF Nat) : CNF Nat := f.map (fun row => row.map (fun l => (n+l.1,l.2)))

private theorem shift_eval (n : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (shift n f).eval a = f.eval (fun v => a (n+v)) := by
  have row (r : Clause Nat) : Clause.eval a (r.map (fun l => (n+l.1,l.2))) =
      r.eval (fun v => a (n+v)) := by
    induction r with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons,Clause.eval_cons,Literal.eval,ih]
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change (Clause.eval a (r.map (fun l => (n+l.1,l.2))) && CNF.eval a (shift n rs)) =
      (r.eval (fun v => a (n+v)) && CNF.eval (fun v => a (n+v)) rs)
    rw [row,ih]

private theorem gadget_model {a : Nat → Bool} {changed : Bool} (h : (formula changed).eval a = true)
    (second : Bool) :
    (Split.Control.formula true).eval (fun v => a ((if second then 20 else 0)+v)) = true := by
  let off := if second then 20 else 0
  rw [←shift_eval]
  have sub : (shift off (Split.Control.formula true)).all (formula changed).contains = true := by
    cases second <;> cases changed <;> decide +revert +kernel
  exact (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
    (CNF.eval_eq_true_iff _ _).mp h r (List.contains_iff_mem.mp (List.all_eq_true.mp sub r hr))

private theorem left_blocks_low {a : Nat → Bool} {changed : Bool} (h : (formula changed).eval a = true)
    (low : a 40 = false) : False := by
  have link : ([(40,true),(0,false)] : Clause Nat) ∈ formula changed := by cases changed <;> decide +kernel
  have unit := (CNF.eval_eq_true_iff _ _).mp h _ link
  have wrong : a 0 = false := by
    simpa only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true,
      low,Bool.false_eq_true,false_or] using unit
  have bad := (Split.Control.raw_pinned true false).mp ⟨a,by simpa using gadget_model h false,wrong⟩
  cases bad

private theorem right_blocks_high {a : Nat → Bool} (h : (formula false).eval a = true)
    (high : a 40 = true) : False := by
  have link : ([(40,false),(20,false)] : Clause Nat) ∈ formula false := by decide +kernel
  have unit := (CNF.eval_eq_true_iff _ _).mp h _ link
  have wrong : a 20 = false := by
    simpa only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true,
      high,Bool.true_eq_false,false_or] using unit
  have bad := (Split.Control.raw_pinned true false).mp ⟨fun v => a (20+v),gadget_model h true,wrong⟩
  cases bad

private def good : Names := [0,1,2,4,6,7,8,9,10,20,21,22,24,26,27,28,29,30,40]

theorem raw_boundary (changed bit : Bool) :
    (∃ a, (formula changed).eval a = true ∧ a 40 = bit) ↔ (changed && bit) = true := by
  constructor
  · rintro ⟨a,valid,pin⟩
    cases bit
    · exact (left_blocks_low valid pin).elim
    · cases changed
      · exact (right_blocks_high valid pin).elim
      · rfl
  · intro h
    obtain ⟨r,b⟩ := Bool.and_eq_true_iff.mp h
    subst changed
    subst bit
    exact ⟨good.contains,by decide +kernel,rfl⟩

private theorem admits_atGuard (changed bit : Bool) : Admits (atGuard changed) bit ↔ (changed && bit) = true := by
  rw [←raw_boundary]
  have same (a : Nat → Bool) : (decoded changed).1.Holds a ∧ (decoded changed).2.eval a = true ↔
      (formula changed).eval a = true := by
    rw [←decoded_raw]
    exact Raw.decode_exact _ a
  exact exists_congr fun a => and_assoc.symm.trans ((same a).and Iff.rfl)

theorem both_boundary_answers (changed bit : Bool) (rank cap held width : Nat) :
    side rank cap held width 40 (packets (atGuard changed)) bit = some (changed && bit) := by
  obtain ⟨answer,found⟩ := side_decides (rank := rank) (cap := cap) (held := held) (width := width)
    bit (covered_packets changed)
  have same := Bool.eq_iff_iff.mpr ((side_exact found).trans (admits_atGuard changed bit))
  exact found.trans (congrArg some same)

theorem shared_cut_decides (changed : Bool) (rank cap held width : Nat) :
    tryAt rank cap held width (atGuard changed) = some changed := by
  rw [try_at_pair]
  change Split.combine (side rank cap held width 40 (packets (atGuard changed)) false,
    side rank cap held width 40 (packets (atGuard changed)) true) = _
  rw [both_boundary_answers,both_boundary_answers,Split.combine_both]
  cases changed <;> rfl

theorem connected_decides (changed : Bool) (rank cap held width : Nat) :
    Separator.solveCNF rank cap held width (formula changed) = some changed := by
  have inPool : 40 ∈ Split.candidates (decoded changed) := Split.mem_candidates.mpr
    (.inl (by cases changed <;> decide +kernel))
  have rescue := scan_from_trial inPool (shared_cut_decides changed rank cap held width)
  have hit : ∃ b, Separator.attempt rank cap held width (formula changed) = some b := by
    unfold Separator.attempt attemptMixed
    rw [prepared]
    cases current : Factor.collect rank cap held width (Factor.pieces (decoded changed)) with
    | none => exact ⟨changed,by simp only [current,Option.orElse_none,rescue]⟩
    | some b => exact ⟨b,by simp only [current,Option.orElse_some]⟩
  obtain ⟨b,h⟩ := hit
  have rawSat : (formula changed).Satisfiable ↔ changed = true := by
    constructor
    · rintro ⟨a,yes⟩
      exact (Bool.and_eq_true_iff.mp ((raw_boundary changed (a 40)).mp ⟨a,yes,rfl⟩)).1
    · intro yes
      obtain ⟨a,valid,_⟩ := (raw_boundary changed true).mpr (by simp [yes])
      exact ⟨a,valid⟩
  have same := Bool.eq_iff_iff.mpr ((Separator.attempt_exact h).trans rawSat)
  simp only [Separator.solveCNF,h,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Control
