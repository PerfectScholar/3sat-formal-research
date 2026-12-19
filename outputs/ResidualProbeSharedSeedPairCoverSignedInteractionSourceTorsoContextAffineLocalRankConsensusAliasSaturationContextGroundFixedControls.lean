import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

/-! The first common pin changes the binary frame. One polarity separates the second pass. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
attribute [local irreducible] step plan Raw.decode Saturation.attempt

def gates : List AffineCertificate.Gate :=
  [(1,2,0,false),(4,5,8,false),(8,6,7,false),(4,9,10,false)]

def exterior (forward : Bool) : CNF Nat :=
  [[(1,false),(3,true)],[(1,true),(3,false)],[(2,false),(3,true)],[(2,true),(3,false)],
    [(0,forward),(4,true)],[(5,true),(11,true)],[(6,true),(11,true)],[(9,true),(11,true)]]

def choices (a b c : Nat) : CNF Nat :=
  [[(a,false),(b,false)],[(a,false),(c,false)],[(b,false),(c,false)]]

def frame (forward : Bool) : CNF Nat := exterior forward ++ choices 5 6 7 ++ [[(9,false),(10,false)]]
def formula (forward : Bool) : CNF Nat := AffineScopedImage.reify gates (frame forward)
def decoded (forward : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame forward)
def projectedBoard : XORSAT.System := (LocalRank.project (decoded true) []).1
def projected (forward : Bool) : Mixed := (projectedBoard,frame forward)

def first (forward : Bool) : Mixed := rewrite (projected forward) [(0,false)]
def second (forward : Bool) : Mixed := if forward then rewrite (first forward) [(4,true)] else first forward

private theorem frame_binary (forward : Bool) : ProjectedPins.Binary (frame forward) := by
  have ok : (frame forward).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases forward <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

theorem raw_width (forward : Bool) : ∀ r ∈ formula forward, r.length ≤ 3 := by
  have ok : (formula forward).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases forward <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

private theorem decoded_raw (forward : Bool) : Raw.decode (formula forward) = decoded forward :=
  Raw.decode_reify _ _ (frame_binary forward)

private theorem project_shape (forward : Bool) : LocalRank.project (decoded forward) [] = projected forward := by
  cases forward <;> apply beq_iff_eq.mp <;> decide +kernel

private def positiveModel : Names := [4,5,9,11]
private def negativeModel : Names := [11]

theorem raw_sat (forward : Bool) : (formula forward).Satisfiable := by
  cases forward
  · exact ⟨negativeModel.contains,by decide +kernel⟩
  · exact ⟨positiveModel.contains,by decide +kernel⟩

private abbrev Sample := Names × Names × Names

private def ordinary (a : Names) : Sample := (a,a,a)

private def read (w : Sample) (v : Nat) : Bool :=
  w.1.contains v + w.2.1.contains v + w.2.2.contains v

private def checked (s : Mixed) (w : Sample) : Bool :=
  AffineRows.test s.1 (read w) &&
    (s.2.eval w.1.contains && s.2.eval w.2.1.contains && s.2.eval w.2.2.contains)

private theorem checked_model {s : Mixed} {w : Sample} (valid : checked s w = true) :
    (ambient s).Holds (read w) := by
  simp only [checked,Bool.and_eq_true] at valid
  rw [ambient,AffineRelativeBasis.holds_append]
  exact ⟨(AffineRows.test_exact _ _).mp valid.1,AffineWidthTwo.mix3
    (ContextComponent.frame_facts_hold valid.2.1.1)
    (ContextComponent.frame_facts_hold valid.2.1.2)
    (ContextComponent.frame_facts_hold valid.2.2)⟩

private def remaining (s : Mixed) (samples : List Sample) : Clause Nat :=
  (candidates s).filter (fun l => samples.all (fun w => read w l.1 == l.2))

private theorem certified_plan {s : Mixed} {samples : List Sample} {pins : Clause Nat}
    (valid : samples.all (checked s) = true) (precise : remaining s samples = pins)
    (unique : (candidates s).Nodup) (size : pins.length ≤ 1) (each : pins ⊆ plan s) :
    plan s = pins := by
  have cover : plan s ⊆ pins := by
    intro l seen
    rw [← precise]
    apply List.mem_filter.mpr
    refine ⟨(plan_sublist s).subset seen,List.all_eq_true.mpr (fun w hw => ?_)⟩
    exact beq_iff_eq.mpr (((plan_exact s l).mp seen).2 _ (checked_model (List.all_eq_true.mp valid w hw)))
  cases pins with
  | nil => exact List.eq_nil_iff_forall_not_mem.mpr (fun _ h => List.not_mem_nil (cover h))
  | cons pin rest =>
    have clear : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    subst rest
    exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup ((plan_sublist s).nodup unique)
      (List.nodup_singleton pin)).mpr fun _ => ⟨fun h => cover h,fun h => each h⟩)

private theorem frame_fact {f : CNF Nat} {e : AffineEquation Nat}
    (thin : ProjectedPins.Binary f) (short : e.vars.length ≤ 2) (scope : e.vars ⊆ f.vars)
    (entailed : ∀ a, f.eval a = true → e.Holds a) :
    e ∈ ContextComponent.frameFacts f := by
  have same : f.filter AffineBinaryAbsorption.binary = f :=
    List.filter_eq_self.mpr fun r used => decide_eq_true (thin r used)
  rw [ContextComponent.frameFacts,same]
  exact (AffineFrameConsequences.hull_iff thin e).mpr ⟨short,scope,entailed⟩

private theorem copies_equal {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {u v : Nat} (there : [(u,false),(v,true)] ∈ f) (back : [(u,true),(v,false)] ∈ f) :
    a u = a v := by
  have two := (CNF.eval_eq_true_iff _ _).mp model
  have x := two _ there
  have y := two _ back
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true] at x y
  cases hu : a u <;> cases hv : a v <;> simp_all

private theorem pin_zero (forward : Bool) : (0,false) ∈ plan (projected forward) := by
  have scope : (0 : Nat) ∈ XORSAT.labels (projected forward).1 := by cases forward <;> decide +kernel
  have parity : (⟨[1,2,0],false⟩ : AffineEquation Nat) ∈ (projected forward).1 := by
    cases forward <;> decide +kernel
  have pairScope : ([1,2] : Names) ⊆ (frame forward).vars := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> cases forward <;> decide +kernel
  have pair : (⟨[1,2],false⟩ : AffineEquation Nat) ∈ ContextComponent.frameFacts (frame forward) := by
    apply frame_fact (frame_binary forward) (by decide) pairScope
    intro a h
    have u : a 1 = a 3 := copies_equal h (by cases forward <;> decide +kernel)
      (by cases forward <;> decide +kernel)
    have v : a 2 = a 3 := copies_equal h (by cases forward <;> decide +kernel)
      (by cases forward <;> decide +kernel)
    change a 1 + (a 2 + 0) = false
    rw [u,v]
    cases a 3 <;> decide
  refine (plan_exact _ _).mpr ⟨scope,fun a m => ?_⟩
  obtain ⟨x,y⟩ := (AffineRelativeBasis.holds_append ..).mp m
  have eqs := x _ parity
  have copy := y _ pair
  change a 1 + (a 2 + (a 0 + 0)) = false at eqs
  change a 1 + (a 2 + 0) = false at copy
  cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₀ : a 0 <;> simp_all

private theorem pin_four : (4,true) ∈ plan (first true) := by
  have scope : (4 : Nat) ∈ XORSAT.labels (first true).1 := by decide +kernel
  have unit : ([(4,true)] : Clause Nat) ∈ (first true).2 := by decide +kernel
  have ref : (4 : Nat) ∈ (first true).2.vars := CNF.mem_vars.mpr ⟨_,unit,true,List.mem_cons_self⟩
  have fact : (pinRow (4,true)) ∈ ContextComponent.frameFacts (first true).2 := by
    apply frame_fact (rewrite_binary (s := projected true) (frame_binary true) _) (by decide)
      (fun _ h => (List.mem_singleton.mp h).symm ▸ ref)
    intro a h
    apply (pin_row_exact (4,true) a).mpr
    have model := (CNF.eval_eq_true_iff _ _).mp h _ unit
    simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff] using model
  exact (plan_exact _ _).mpr ⟨scope,fun a h => (pin_row_exact (4,true) a).mp
    ((AffineRelativeBasis.holds_append ..).mp h |>.2 _ fact)⟩

private def laterForward : List Sample :=
  [ordinary [1,2,3,4,5,9,11],ordinary [4,7,10,11],ordinary [1,2,3,4,6,9,11]]
private def laterReverse : List Sample :=
  [ordinary [11],ordinary [1,2,3,4,5,9,11],ordinary [1,2,3,4,6,10,11],ordinary [1,2,3,4,7,9,11]]
private def firstSamples (forward : Bool) : List Sample :=
  if forward then ([0,11],[4,11],[0,4,11]) :: laterForward else laterReverse

theorem first_plan (forward : Bool) : plan (projected forward) = [(0,false)] := by
  apply certified_plan (samples := firstSamples forward)
  · cases forward <;> decide +kernel
  · cases forward <;> apply beq_iff_eq.mp <;> decide +kernel
  · cases forward <;> decide +kernel
  · decide
  · exact fun _ h => (List.mem_singleton.mp h).symm ▸ pin_zero forward

theorem second_plans : plan (first true) = [(4,true)] ∧ plan (first false) = [] := by
  constructor
  · apply certified_plan (samples := laterForward)
    · decide +kernel
    · apply beq_iff_eq.mp; decide +kernel
    · decide +kernel
    · decide
    · exact fun _ h => (List.mem_singleton.mp h).symm ▸ pin_four
  · apply certified_plan (samples := laterReverse)
    · decide +kernel
    · apply beq_iff_eq.mp; decide +kernel
    · decide +kernel
    · decide
    · exact List.nil_subset _

theorem second_is_stable (forward : Bool) : plan (second forward) = [] := by
  cases forward
  · exact second_plans.2
  · apply certified_plan (samples := laterForward)
    · decide +kernel
    · apply beq_iff_eq.mp; decide +kernel
    · decide +kernel
    · decide
    · exact List.nil_subset _

private theorem first_step (forward : Bool) : step (projected forward) = first forward := by
  rw [step,first_plan]
  rfl

private theorem second_step (forward : Bool) : step (first forward) = second forward := by
  cases forward
  · rw [step,second_plans.2]
    rfl
  · rw [step,second_plans.1]
    rfl

private theorem old_prepared (forward : Bool) : ContextGround.prepare (Raw.decode (formula forward)) = first forward := by
  rw [decoded_raw,ContextGround.prepare,project_shape,ground,first_plan]
  rfl

private theorem iterate_shape (forward : Bool) : (step^[2]) (projected forward) = second forward := by
  rw [Function.iterate_succ_apply',Function.iterate_one,first_step,second_step]

theorem prepared (forward : Bool) : prepare (Raw.decode (formula forward)) = second forward := by
  rw [decoded_raw,prepare,project_shape,close]
  have enough : 2 ≤ fuel (projected forward) := by cases forward <;> decide +kernel
  have split : fuel (projected forward) = fuel (projected forward) - 2 + 2 :=
    (Nat.sub_add_cancel enough).symm
  rw [split,Function.iterate_add_apply,iterate_shape]
  exact Function.iterate_fixed ((step_fixed _).mpr (second_is_stable forward)) _

theorem genuine_sites (forward : Bool) :
    (layout (first forward)).1.length = 2 ∧ (layout (second forward)).1.length = (if forward then 3 else 2) ∧
      ((second forward).1.filter fun e => e.vars.length == 3).length = 1 := by
  cases forward <;> decide +kernel

private def hubSite : Names := ((layout (first true)).1.find? (·.contains 4)).getD []

private def outsideFirst (forward : Bool) : CNF Nat := (layout (first forward)).2

private theorem hub_used (forward : Bool) : hubSite ∈ (layout (first forward)).1 := by
  cases forward <;> decide +kernel

private def outsideWords : List Names :=
  [[4,11],[4,5,11],[4,6,11],[4,5,6,11],
   [4,9,11],[4,5,9,11],[4,6,9,11],[4,5,6,9,11]]

private theorem first_too_many (forward : Bool) :
    4 < (ProjectedPins.projection (outsideFirst forward)
      (boundary (outsideFirst forward).distinctVars hubSite)).length := by
  have thin : ProjectedPins.Binary (outsideFirst forward) := by
    have ok : (outsideFirst forward).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
      cases forward <;> decide +kernel
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)
  let portNames := boundary (outsideFirst forward).distinctVars hubSite
  let stamps := outsideWords.map (fun a => stamp portNames a.contains)
  have spread : stamps.Nodup := by cases forward <;> decide +revert +kernel
  have models : outsideWords.all (fun a => (outsideFirst forward).eval a.contains) = true := by
    cases forward <;> decide +kernel
  have included : stamps ⊆ ProjectedPins.projection (outsideFirst forward) portNames := by
    intro word seen
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp seen
    exact (ProjectedPins.projection_exact thin _ _).mpr ⟨a.contains,List.all_eq_true.mp models a ha,rfl⟩
  have prior := spread.length_le_of_subset included
  have size : stamps.length = 8 := rfl
  change 4 < (ProjectedPins.projection (outsideFirst forward) portNames).length
  omega

private theorem first_declines (forward : Bool) (rank held width : Nat) :
    Saturation.attempt rank 4 held width (first forward) = none := by
  have live : Satisfiable (first forward) := by
    rw [←old_prepared]
    exact (ContextGround.prepare_sat _).mpr ((Raw.decode_sat _).mpr (raw_sat forward))
  obtain ⟨a,holds,_⟩ := live
  have thin : ProjectedPins.Binary (first forward).2 :=
    rewrite_binary (s := projected forward) (frame_binary forward) _
  have count : 4 < (ProjectedPins.projection (layout (first forward)).2
      (boundary (layout (first forward)).2.distinctVars hubSite)).length := first_too_many forward
  rw [Saturation.attempt,ComponentBinary.collect_none_of_large_projection thin ⟨a,holds⟩ (hub_used forward) count,
    Option.bind_none]

theorem one_pass_declines (forward : Bool) (rank held width : Nat) :
    ContextGround.attempt rank 4 held width (formula forward) = none := by
  change Saturation.attempt rank 4 held width (ContextGround.prepare (Raw.decode (formula forward))) = none
  rw [old_prepared]
  exact first_declines forward rank held width

theorem reverse_still_declines (rank held width : Nat) :
    Fixed.attempt rank 4 held width (formula false) = none := by
  change Saturation.attempt rank 4 held width (prepare (Raw.decode (formula false))) = none
  rw [prepared]
  exact first_declines false rank held width

theorem two_pass_accepts (held width : Nat) :
    Fixed.attempt 1 4 held width (formula true) = some true := by
  have thin : ProjectedPins.Binary (second true).2 :=
    rewrite_binary (s := first true) (rewrite_binary (s := projected true) (frame_binary true) _) _
  have ranks : (layout (second true)).1.all
      (fun b => Decidable.decide ((piece (second true) b).1.length ≤ 1)) = true := by decide +kernel
  have ports : (layout (second true)).1.all
      (fun b => Decidable.decide ((boundary (layout (second true)).2.distinctVars b).length ≤ 2)) = true :=
    by decide +kernel
  obtain ⟨answer,report⟩ := LocalRank.attempt_of_two_ports (k := 1) (cap := 4) thin (by decide)
    (fun b used => of_decide_eq_true (List.all_eq_true.mp ranks b used))
    (fun b used => of_decide_eq_true (List.all_eq_true.mp ports b used))
  have covered := Saturation.attempt_retains (Alias.attempt_retains (Closure.attempt_retains
    (Consensus.attempt_retains (Tables.attempt_retains (held := held) (width := width) report))))
  have hit : Fixed.attempt 1 4 held width (formula true) = some answer := by
    simpa only [Fixed.attempt,Fixed.attemptMixed,prepared] using covered
  exact hit.trans (congrArg some ((Fixed.attempt_exact hit).mpr (raw_sat true)))

theorem matched_second_pass (held width : Nat) :
    ContextGround.attempt 1 4 held width (formula true) = none ∧
      Fixed.solveCNF 1 4 held width (formula true) = some true ∧
      Fixed.attempt 1 4 held width (formula false) = none ∧ (formula false).Satisfiable := by
  refine ⟨one_pass_declines true 1 held width,?_,reverse_still_declines 1 held width,raw_sat false⟩
  simp only [Fixed.solveCNF,two_pass_accepts,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Control
