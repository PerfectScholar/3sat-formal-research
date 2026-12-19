import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactor
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplitControls

/-! A forced ordinary connector hides two regions which can pick their splits independently. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] UnitGround.learn GuardImplicationTable.build Raw.decode Factor.ground ask collect Split.narrowAnswer

def gatesAt (base : Nat) : List AffineCertificate.Gate :=
  [(base+1,base+2,base+3,false),(base+1,base+4,base+5,false),
    (base+1,base+6,base+7,true),(base+1,base+8,base+9,true)]

def frameAt (base : Nat) (changed : Bool) : CNF Nat :=
  [[(base,false),(base+1,true)],[(base,true),(base+1,false)],
    [(base+2,true),(base+10,true)],[(base+4,true),(base+10,true)]] ++
    Split.Control.band (base+2) false ++ Split.Control.band (base+6) changed

def links : CNF Nat := [[(40,true)],[(40,true),(0,true)],[(40,true),(20,true)]]

def gates : List AffineCertificate.Gate := gatesAt 0 ++ gatesAt 20
def frame (changed : Bool) : CNF Nat := frameAt 0 true ++ frameAt 20 changed ++ links
def formula (changed : Bool) : CNF Nat := AffineScopedImage.reify gates (frame changed)
def decoded (changed : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame changed)
def reduced (changed : Bool) : Mixed := ContextGround.rewrite (decoded changed) [(40,true)]

private theorem binary_frame (changed : Bool) : ProjectedPins.Binary (frame changed) := by
  have small : (frame changed).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases changed <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr)

theorem raw_width (changed : Bool) : ∀ r ∈ formula changed, r.length ≤ 3 := by
  have small : (formula changed).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases changed <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr)

private theorem decoded_raw (changed : Bool) : Raw.decode (formula changed) = decoded changed :=
  Raw.decode_reify _ _ (binary_frame changed)

private def frameWords (changed : Bool) : List Names :=
  [[2,4,6],
    if changed then [0,1,3,4,6,7,8,9,10] else [0,1,3,4,7,8,10],
    if changed then [0,1,2,5,8,10] else [0,1,2,5,6,8,9,10]]

private def samples (changed : Bool) : List Names :=
  ((frameWords true).zip (frameWords changed)).map fun (l,r) => 40 :: (l ++ r.map (20+·))

private def agrees (changed : Bool) (l : Lit) : Bool :=
  (samples changed).all (fun w => w.contains l.1 == l.2)

private theorem valid_samples (changed : Bool) :
    (samples changed).all (fun w => (frame changed).eval w.contains) = true := by
  cases changed <;> decide +kernel

private theorem learn_sublist (f : CNF Nat) :
    (UnitGround.learn f).Sublist (GuardImplicationTable.vertices f) := by
  unfold UnitGround.learn
  exact List.filter_sublist

private theorem learn_singleton_of_models (f : CNF Nat) (thin : ProjectedPins.Binary f)
    (models : List Names) (l : Lit)
    (valid : models.all (fun w => f.eval w.contains) = true)
    (only : (GuardImplicationTable.vertices f).filter
      (fun k => models.all (fun w => w.contains k.1 == k.2)) = [l])
    (inReport : l ∈ UnitGround.learn f) : UnitGround.learn f = [l] := by
  let pins := UnitGround.learn f
  let check := fun k : Lit => models.all (fun w => w.contains k.1 == k.2)
  have filterPins : pins.filter check = pins := by
    apply List.filter_eq_self.mpr
    intro k listed
    have fixed := ((UnitGround.learn_exact thin k).mp listed).2
    exact List.all_eq_true.mpr (fun w hw => beq_iff_eq.mpr
      (fixed w.contains (List.all_eq_true.mp valid w hw)))
  have sub : pins.Sublist [l] := by
    have smaller : (pins.filter check).Sublist ((GuardImplicationTable.vertices f).filter check) :=
      (learn_sublist f).filter check
    rw [filterPins] at smaller
    exact only ▸ smaller
  exact sub.antisymm (List.singleton_sublist.mpr inReport)

private theorem guard_report (changed : Bool) : (40,true) ∈ UnitGround.learn (frame changed) := by
  have unit : ([(40,true)] : Clause Nat) ∈ frame changed := by cases changed <;> decide +kernel
  have scope : 40 ∈ (frame changed).vars := CNF.mem_vars.mpr ⟨_,unit,true,List.mem_cons_self⟩
  exact (UnitGround.learn_exact (binary_frame changed) (40,true)).mpr ⟨scope,fun a model => by
    have sat := (CNF.eval_eq_true_iff _ _).mp model _ unit
    simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff] using sat⟩

private theorem unique_sample_pin (changed : Bool) :
    (GuardImplicationTable.vertices (frame changed)).filter (agrees changed) = [(40,true)] := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

theorem learn_guard (changed : Bool) : learned (decoded changed) = [(40,true)] := by
  have same : (frame changed).filter AffineBinaryAbsorption.binary = frame changed :=
    List.filter_eq_self.mpr fun r used => decide_eq_true (binary_frame changed r used)
  change UnitGround.learn ((frame changed).filter AffineBinaryAbsorption.binary) = _
  rw [same]
  exact learn_singleton_of_models _ (binary_frame changed) (samples changed) (40,true)
    (valid_samples changed) (unique_sample_pin changed) (guard_report changed)

private theorem grounded_raw (changed : Bool) : Factor.ground (Raw.decode (formula changed)) = reduced changed := by
  rw [Factor.ground,decoded_raw,learn_guard]
  rfl

theorem splits_connected (changed : Bool) :
    (scopes (decoded changed)).length = 1 ∧ (scopes (reduced changed)).length = 3 := by
  cases changed <;> decide +kernel

private def namedScope (changed : Bool) (v : Nat) : Names :=
  ((scopes (reduced changed)).find? (·.contains v)).getD []

private def region (changed : Bool) (v : Nat) : Mixed :=
  part (reduced changed) (namedScope changed v)

private def menu (changed : Bool) : List Mixed :=
  [constants (reduced changed),region changed 1,region changed 21,region changed 40]

private theorem pieces_menu (changed : Bool) : pieces (reduced changed) ⊆ menu changed := by
  have all : (pieces (reduced changed)).all (menu changed).contains = true := by cases changed <;> decide +kernel
  exact fun _ seen => List.contains_iff_mem.mp (List.all_eq_true.mp all _ seen)

private theorem simple_part (changed : Bool) :
    (Split.narrowAnswer (constants (reduced changed))).isSome = true ∧
      (Split.narrowAnswer (region changed 40)).isSome = true := by
  cases changed <;> decide +kernel

private theorem regional_splits (changed second : Bool) (rank cap held width : Nat) :
    ∃ bit, ask rank cap held width (region changed (if second then 21 else 1)) = some bit := by
  let v := if second then 21 else 1
  let s := region changed v
  have thin : s.2.all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases second <;> cases changed <;> decide +revert +kernel
  have named : v ∈ XORSAT.labels s.1 := by cases second <;> cases changed <;> decide +revert +kernel
  have check : s.1.all (fun e => Decidable.decide (e.vars.length ≤ 2) ||
      (Decidable.decide (e.vars.length ≤ 3) && e.vars.contains v)) = true := by
    cases second <;> cases changed <;> decide +revert +kernel
  refine ask_decides_of_pivot (fun _ hr => of_decide_eq_true (List.all_eq_true.mp thin _ hr)) named ?_
  intro e he
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check e he) with narrow | broad
  · exact .inl (of_decide_eq_true narrow)
  · exact .inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp broad).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp broad).2⟩

theorem one_pin_leaves_a_ternary_row (changed : Bool) (v : Nat) (b : Bool) :
    ∃ e ∈ (ContextGround.rewrite (reduced changed) [(v,b)]).1, e.vars.length = 3 := by
  have left : (⟨[1,2,3],false⟩ : AffineEquation Nat) ∈ (reduced changed).1 := by
    cases changed <;> decide +kernel
  have right : (⟨[21,22,23],false⟩ : AffineEquation Nat) ∈ (reduced changed).1 := by
    cases changed <;> decide +kernel
  have keep (e : AffineEquation Nat) (used : e ∈ (reduced changed).1)
      (three : e.vars.length = 3) (outside : v ∉ e.vars) :
      ∃ q ∈ (ContextGround.rewrite (reduced changed) [(v,b)]).1, q.vars.length = 3 := by
    refine ⟨ContextGround.reduceRow [(v,b)] e,List.mem_map_of_mem used,?_⟩
    have same : (ContextGround.reduceRow [(v,b)] e).vars = e.vars := by
      apply List.filter_eq_self.mpr
      intro w hw
      have apart : w ≠ v := fun h => outside (h ▸ hw)
      simp [ContextGround.assigned,apart]
    rw [same,three]
  by_cases first : v ∈ ([1,2,3] : Names)
  · refine keep _ right rfl ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first ⊢
    rcases first with rfl | rfl | rfl <;> decide
  · exact keep _ left rfl first

private def shift (n : Nat) (f : CNF Nat) : CNF Nat :=
  f.map (fun row => row.map (fun l => (n+l.1,l.2)))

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

private def satisfyingBits : Names := [0,1,2,4,6,7,8,9,10,20,21,22,24,26,27,28,29,30,40]

theorem raw_verdict (changed : Bool) : (formula changed).Satisfiable ↔ changed = true := by
  cases changed
  · constructor
    · rintro ⟨a,model⟩
      have all : (shift 20 (Split.Control.formula false)).all (formula false).contains = true := by decide +kernel
      have right : (shift 20 (Split.Control.formula false)).eval a = true :=
        (CNF.eval_eq_true_iff _ _).mpr fun r used =>
          (CNF.eval_eq_true_iff _ _).mp model r (List.contains_iff_mem.mp (List.all_eq_true.mp all r used))
      rw [shift_eval] at right
      have no := (Split.Control.raw_pinned false (a 20)).mp ⟨fun v => a (20+v),right,rfl⟩
      simp at no
    · intro bad
      cases bad
  · exact ⟨fun _ => rfl,fun _ => ⟨satisfyingBits.contains,by decide +kernel⟩⟩

private theorem every_answer (changed : Bool) (rank cap held width : Nat) :
    ∀ p ∈ pieces (reduced changed), ∃ b, ask rank cap held width p = some b := by
  intro p hp
  have inMenu : p ∈ menu changed := pieces_menu changed hp
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at inMenu
  rcases inMenu with rfl | rfl | rfl | rfl
  · obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (simple_part changed).1
    exact ⟨b,by simp only [ask,h,Option.orElse_some]⟩
  · exact regional_splits changed false rank cap held width
  · exact regional_splits changed true rank cap held width
  · obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (simple_part changed).2
    exact ⟨b,by simp only [ask,h,Option.orElse_some]⟩

theorem factored_decides (changed : Bool) (rank cap held width : Nat) :
    Factor.attempt rank cap held width (formula changed) = some changed := by
  let ps := pieces (reduced changed)
  have definite : ∃ bit, collect rank cap held width ps = some bit := by
    by_cases bad : ∃ p ∈ ps, ask rank cap held width p = some false
    · exact ⟨false,(collect_false ..).mpr bad⟩
    · refine ⟨true,(collect_true ..).mpr (fun p used => ?_)⟩
      obtain ⟨b,h⟩ := every_answer changed rank cap held width p used
      cases b
      · exact (bad ⟨p,used,h⟩).elim
      · exact h
  obtain ⟨b,h⟩ := definite
  have reply : attempt rank cap held width (formula changed) = some b := by
    simpa only [attempt,attemptMixed,grounded_raw] using h
  exact reply.trans (congrArg some (Bool.eq_iff_iff.mpr ((attempt_exact reply).trans (raw_verdict changed))))

theorem matched_connected (changed : Bool) (rank held width : Nat) :
    Factor.solveCNF rank 4 held width (formula changed) = some changed := by
  simp only [Factor.solveCNF,factored_decides,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Control
