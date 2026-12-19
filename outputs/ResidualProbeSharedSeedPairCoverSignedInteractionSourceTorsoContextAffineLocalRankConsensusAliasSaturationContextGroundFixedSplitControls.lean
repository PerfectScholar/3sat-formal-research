import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplit
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

/-! One exterior selector conditions a large joined parity site. A one-literal change opens one branch. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
attribute [local irreducible] ContextGround.plan Fixed.close Fixed.prepare Raw.decode Saturation.attempt
  branch tryAt scan onPrepared

def band (x : Nat) (changed : Bool) : CNF Nat :=
  [[(x,true),(x+2,true)],[(x,true),(x+3,false)],
    [(x+1,false),(x+2,true)],[(x+1,false),(x+3,changed)]]

def bridge : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],[(2,true),(10,true)],[(4,true),(10,true)]]

def frame (changed : Bool) : CNF Nat := bridge ++ band 2 false ++ band 6 changed

def gates : List AffineCertificate.Gate := [(1,2,3,false),(1,4,5,false),(1,6,7,true),(1,8,9,true)]
def formula (changed : Bool) : CNF Nat := AffineScopedImage.reify gates (frame changed)
def decoded (changed : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame changed)
def board : XORSAT.System := (LocalRank.project (decoded false) []).1
def projected (changed : Bool) : Mixed := (board,frame changed)

private theorem binary_frame (changed : Bool) : ProjectedPins.Binary (frame changed) := by
  have all : (frame changed).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases changed <;> decide +kernel
  exact fun _ h => of_decide_eq_true (List.all_eq_true.mp all _ h)

theorem raw_width (changed : Bool) : ∀ r ∈ formula changed, r.length ≤ 3 := by
  have all : (formula changed).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases changed <;> decide +kernel
  exact fun _ h => of_decide_eq_true (List.all_eq_true.mp all _ h)

private theorem decoded_raw (changed : Bool) : Raw.decode (formula changed) = decoded changed :=
  Raw.decode_reify _ _ (binary_frame changed)

private theorem project_shape (changed : Bool) : LocalRank.project (decoded changed) [] = projected changed := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

theorem external_selector (changed : Bool) :
    0 ∈ (projected changed).2.vars ∧ 0 ∉ XORSAT.labels (projected changed).1 := by
  cases changed <;> decide +kernel

private abbrev Sample := Names × Names × Names
private def read (w : Sample) (v : Nat) : Bool := w.1.contains v + w.2.1.contains v + w.2.2.contains v

private def samples (changed : Bool) : List Sample :=
  [([2,6,10],[4,6,10],[2,4,6,8,10]),
    if changed then ([2,6,10],[2,3,4,8,10],[2,5,6,7,8,9,10])
    else ([2,6,10],[2,3,4,7,8,10],[2,5,6,8,9,10]),
    ([0,1,2,6,10],[0,1,2,8,10],[0,1,2,4,6,8,10])]

private def tested (s : Mixed) (w : Sample) : Bool :=
  AffineRows.test s.1 (read w) && (s.2.eval w.1.contains && s.2.eval w.2.1.contains && s.2.eval w.2.2.contains)

private theorem certified_models {s : Mixed} {w : Sample} (good : tested s w = true) :
    (ContextGround.ambient s).Holds (read w) := by
  simp only [tested,Bool.and_eq_true] at good
  rw [ContextGround.ambient,AffineRelativeBasis.holds_append]
  exact ⟨(AffineRows.test_exact _ _).mp good.1,AffineWidthTwo.mix3
    (ContextComponent.frame_facts_hold good.2.1.1) (ContextComponent.frame_facts_hold good.2.1.2)
    (ContextComponent.frame_facts_hold good.2.2)⟩

private theorem tested_samples (changed : Bool) : (samples changed).all (tested (projected changed)) = true := by
  cases changed <;> decide +kernel

theorem no_unconditional_plan (changed : Bool) : ContextGround.plan (projected changed) = [] := by
  let agrees := fun l : Lit => (samples changed).all (fun w => read w l.1 == l.2)
  have dropped : ((ContextGround.candidates (projected changed)).filter agrees).isEmpty = true := by
    cases changed <;> decide +revert +kernel
  have empty : (ContextGround.candidates (projected changed)).filter agrees = [] :=
    List.isEmpty_iff.mp dropped
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l listed
  obtain ⟨name,forced⟩ := (ContextGround.plan_exact _ l).mp listed
  have menu : l ∈ ContextGround.candidates (projected changed) := by
    refine List.mem_flatMap.mpr ⟨l.1,name,?_⟩
    obtain ⟨v,b⟩ := l
    cases b <;> simp [ContextGround.alternatives]
  have valid : agrees l = true := List.all_eq_true.mpr fun w hw =>
    beq_iff_eq.mpr (forced _ (certified_models (List.all_eq_true.mp (tested_samples changed) w hw)))
  have kept : l ∈ (ContextGround.candidates (projected changed)).filter agrees :=
    List.mem_filter.mpr ⟨menu,valid⟩
  exact List.not_mem_nil (empty ▸ kept)

private theorem unchanged (changed : Bool) : Fixed.prepare (Raw.decode (formula changed)) = projected changed := by
  rw [Fixed.prepare,decoded_raw,project_shape,Fixed.close]
  exact Function.iterate_fixed ((Fixed.step_fixed _).mpr (no_unconditional_plan changed)) _

private theorem after_external_is_narrow (changed b : Bool) :
    AffineWidthTwo.Narrow (conditioned (projected changed) (0,b)).1 := by
  let s := ContextGround.rewrite (projected changed) [(0,b)]
  have seen : (1 : Nat) ∈ XORSAT.labels s.1 := by cases changed <;> cases b <;> decide +revert +kernel
  have unit : ([(1,b)] : Clause Nat) ∈ s.2 := by cases changed <;> cases b <;> decide +revert +kernel
  have thin : ProjectedPins.Binary s.2 := ContextGround.rewrite_binary (s := projected changed) (binary_frame changed) _
  have support : s.1.all (fun e => (Decidable.decide (e.vars.length ≤ 2)) ||
      ((Decidable.decide (e.vars.length ≤ 3)) && e.vars.contains 1)) = true := by
    cases changed <;> cases b <;> decide +revert +kernel
  unfold conditioned
  apply close_narrow_of_pin (plan_of_frame_unit thin seen unit)
  intro e he
  have fit := List.all_eq_true.mp support e he
  rcases Bool.or_eq_true_iff.mp fit with short | h
  · exact .inl (of_decide_eq_true short)
  · exact .inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2⟩

private theorem even_pair {p x y rhs : Bool} (gate : p + (x + (y + 0)) = rhs) (has : p = rhs) : x = y := by
  rw [has] at gate
  cases rhs <;> cases x <;> cases y <;> revert gate <;> decide

private theorem band_conflict (x : Nat) (a : Nat → Bool) (sat : (band x false).eval a = true)
    (first : a x = a (x+1)) (second : a (x+2) = a (x+3)) : False := by
  have all := (CNF.eval_eq_true_iff _ _).mp sat
  have c1 := all _ (by simp [band] : [(x,true),(x+2,true)] ∈ band x false)
  have c2 := all _ (by simp [band] : [(x,true),(x+3,false)] ∈ band x false)
  have c3 := all _ (by simp [band] : [(x+1,false),(x+2,true)] ∈ band x false)
  have c4 := all _ (by simp [band] : [(x+1,false),(x+3,false)] ∈ band x false)
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true] at c1 c2 c3 c4
  rw [← first] at c3 c4
  rw [← second] at c2 c4
  cases hp : a x <;> cases hq : a (x+2) <;> simp_all

private theorem gate_holds {changed : Bool} {g : AffineCertificate.Gate} {a : Nat → Bool}
    (valid : (formula changed).eval a = true) (used : g ∈ gates) :
    (AffineCertificate.equation g).Holds a := by
  apply (AffineCertificate.rows_equation a g).mp
  exact (CNF.eval_eq_true_iff _ _).mpr fun r hr => (CNF.eval_eq_true_iff _ _).mp valid r
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,used,hr⟩))

private theorem ordinary_model {changed : Bool} {a : Nat → Bool}
    (valid : (formula changed).eval a = true) :
    bridge.eval a = true ∧ (band 2 false).eval a = true ∧ (band 6 changed).eval a = true := by
  have ordinary : (frame changed).eval a = true :=
    (CNF.eval_eq_true_iff _ _).mpr fun r hr => (CNF.eval_eq_true_iff _ _).mp valid r (List.mem_append_right _ hr)
  simpa only [frame,CNF.eval_append,Bool.and_eq_true,and_assoc] using ordinary

private theorem selector_value {a : Nat → Bool} (sat : bridge.eval a = true) : a 0 = a 1 := by
  have h₁ := (CNF.eval_eq_true_iff _ _).mp sat _ (by simp [bridge] : [(0,false),(1,true)] ∈ bridge)
  have h₂ := (CNF.eval_eq_true_iff _ _).mp sat _ (by simp [bridge] : [(0,true),(1,false)] ∈ bridge)
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true] at h₁ h₂
  cases hl : a 0 <;> cases hr : a 1 <;> simp_all

private theorem low_impossible {changed : Bool} {a : Nat → Bool}
    (model : (formula changed).eval a = true) (low : a 0 = false) : False := by
  have ordinary := ordinary_model model
  have p : a 1 = false := (selector_value ordinary.1).symm.trans low
  have r1 := gate_holds model (by decide +kernel : (1,2,3,false) ∈ gates)
  have r2 := gate_holds model (by decide +kernel : (1,4,5,false) ∈ gates)
  exact band_conflict 2 a ordinary.2.1 (even_pair r1 p) (even_pair r2 p)

private theorem high_impossible {a : Nat → Bool}
    (model : (formula false).eval a = true) (high : a 0 = true) : False := by
  have ordinary := ordinary_model model
  have p : a 1 = true := (selector_value ordinary.1).symm.trans high
  have r1 := gate_holds model (by decide +kernel : (1,6,7,true) ∈ gates)
  have r2 := gate_holds model (by decide +kernel : (1,8,9,true) ∈ gates)
  exact band_conflict 6 a ordinary.2.2 (even_pair r1 p) (even_pair r2 p)

private def yes : Names := [0,1,2,4,6,7,8,9,10]

theorem raw_pinned (changed b : Bool) :
    (∃ a, (formula changed).eval a = true ∧ a 0 = b) ↔ (changed && b) = true := by
  constructor
  · rintro ⟨a,model,h⟩
    cases b
    · exact (low_impossible model h).elim
    · cases changed
      · exact (high_impossible model h).elim
      · rfl
  · intro yesBit
    have ⟨left,right⟩ := Bool.and_eq_true_iff.mp yesBit
    subst changed
    subst b
    exact ⟨yes.contains,by decide +kernel,rfl⟩

private theorem projected_pinned (changed b : Bool) :
    (∃ a, (projected changed).1.Holds a ∧ (projected changed).2.eval a = true ∧ a 0 = b) ↔
      (changed && b) = true := by
  rw [← raw_pinned,← project_shape,← decoded_raw]
  constructor
  · rintro ⟨a,e,clauses,pin⟩
    obtain ⟨w,core,agree⟩ := (BeforePhases.project_visible _ [] a).mp e
    have inOrdinary : 0 ∈ (Raw.decode (formula changed)).2.vars := by
      rw [decoded_raw]
      exact (external_selector changed).1
    have same : (Raw.decode (formula changed)).2.eval w = (Raw.decode (formula changed)).2.eval a :=
      CNF.eval_congr (fun v used => agree v (.inl used))
    exact ⟨w,(Raw.decode_exact _ w).mp ⟨core,same.trans clauses⟩,(agree 0 (.inl inOrdinary)).trans pin⟩
  · rintro ⟨a,model,pin⟩
    have ⟨core,clauses⟩ := (Raw.decode_exact _ a).mpr model
    exact ⟨a,(BeforePhases.project_visible _ [] a).mpr ⟨a,core,fun _ _ => rfl⟩,clauses,pin⟩

theorem external_branches (changed b : Bool) (rank cap held width : Nat) :
    branch rank cap held width (projected changed) (0,b) = some (changed && b) := by
  obtain ⟨x,hit⟩ := branch_decided_of_narrow (rank := rank) (cap := cap) (held := held) (width := width)
    (after_external_is_narrow changed b) (binary_frame changed)
  have same := Bool.eq_iff_iff.mpr ((branch_exact hit).trans (projected_pinned changed b))
  exact hit.trans (congrArg some same)

private def hub : Names := (layout (projected false)).1.headD []
private def outer (changed : Bool) : CNF Nat := (layout (projected changed)).2
private def outerWords : List Names :=
  [[10],[0,1,10],[2,10],[0,1,2,10],[4,10],[0,1,4,10],[2,4,10],[0,1,2,4,10]]

private theorem old_budget_exceeded (changed : Bool) :
    4 < (ProjectedPins.projection (outer changed) (boundary (outer changed).distinctVars hub)).length := by
  let ps := boundary (outer changed).distinctVars hub
  let stamps := outerWords.map (fun a => stamp ps a.contains)
  have spread : stamps.Nodup := by cases changed <;> decide +revert +kernel
  have models : outerWords.all (fun a => (outer changed).eval a.contains) = true := by
    cases changed <;> decide +kernel
  have thin : ProjectedPins.Binary (outer changed) := cross_width (s := projected changed) (binary_frame changed)
  have subset : stamps ⊆ ProjectedPins.projection (outer changed) ps := by
    intro word used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    exact (ProjectedPins.projection_exact thin ps _).mpr ⟨a.contains,List.all_eq_true.mp models a ha,rfl⟩
  have count := spread.length_le_of_subset subset
  have size : stamps.length = 8 := rfl
  change 4 < (ProjectedPins.projection (outer changed) ps).length
  omega

theorem no_split_declines (changed : Bool) (rank held width : Nat) :
    Fixed.attempt rank 4 held width (formula changed) = none := by
  have used : hub ∈ (layout (projected changed)).1 := by cases changed <;> decide +kernel
  have live : XORSAT.Satisfiable (projected changed).1 := by
    have inSamples : (([2,6,10],[4,6,10],[2,4,6,8,10]) : Sample) ∈ samples changed := by
      cases changed <;> decide +kernel
    have model := certified_models (List.all_eq_true.mp (tested_samples changed) _ inSamples)
    exact ⟨_,((AffineRelativeBasis.holds_append ..).mp model).1⟩
  change Saturation.attempt rank 4 held width (Fixed.prepare (Raw.decode (formula changed))) = none
  rw [unchanged,Saturation.attempt,ComponentBinary.collect_none_of_large_projection
    (binary_frame changed) live used (old_budget_exceeded changed),Option.bind_none]

theorem external_two_sides (changed : Bool) (rank cap held width : Nat) :
    tryAt rank cap held width (projected changed) 0 = some changed := by
  rw [try_at_pair,external_branches,external_branches,combine_both]
  cases changed <;> rfl

theorem split_decides (changed : Bool) (rank held width : Nat) :
    Split.solveCNF rank 4 held width (formula changed) = some changed := by
  have inPool : 0 ∈ candidates (projected changed) := mem_candidates.mpr (.inl (external_selector changed).1)
  have hit := scan_of_trial inPool (external_two_sides changed rank 4 held width)
  have old : Saturation.attempt rank 4 held width (projected changed) = none := by
    have h := no_split_declines changed rank held width
    change Saturation.attempt rank 4 held width (Fixed.prepare (Raw.decode (formula changed))) = none at h
    rwa [unchanged] at h
  simp only [Split.solveCNF,Split.attempt,Split.attemptMixed,onPrepared,unchanged,old,Option.orElse_none,hit,
    Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split.Control
