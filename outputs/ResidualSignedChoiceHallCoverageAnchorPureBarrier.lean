import ResidualSignedChoiceHallCoverageAnchorTransfer
import ResidualSignedChoiceHallCoverageAnchorPure
import ResidualPureSweepBarrier

/-! Locate the pure-literal boundary inside the occurrence reduction. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.PureCleanup

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support_mem)
open OccurrenceComponentCount (image normalize)
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)

set_option maxHeartbeats 2000000

private abbrev paddedSource (f : CNF Nat) := normalize (staging f)

private theorem padded_three {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ paddedSource f,r.length = 3 :=
  OccurrenceComponentCount.normalize_three (fun r used => (staging_three width r used).le)

private theorem prefix_taut :
    SignedPropagationSubstitution.tautology OccurrenceBarrier.Connected.taut = true := by decide

private theorem spare_clean : SignedPropagationSubstitution.tautology spare = false := by decide

private theorem spare_in_source {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    spare ∈ sourceCore (paddedSource f) := by
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [spare_clean]⟩
  change spare ∈ OccurrenceComponentCount.normalize (staging f)
  rw [staging_normalize width]
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem no_spare_negative {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {r : Clause Nat} (used : r ∈ sourceCore (paddedSource f)) : (0,false) ∉ r := by
  obtain ⟨inSource,clean⟩ := List.mem_filter.mp used
  change r ∈ OccurrenceComponentCount.normalize (staging f) at inSource
  rw [staging_normalize width] at inSource
  rcases List.mem_cons.mp inSource with rfl | inStaging
  · simp [prefix_taut] at clean
  rcases List.mem_cons.mp inStaging with rfl | renamed
  · decide
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp renamed
  intro bad
  obtain ⟨l,_,eq⟩ := List.mem_map.mp bad
  have impossible := congrArg (fun p : Literal Nat => p.1) eq
  change l.1 + 3 = 0 at impossible
  omega

theorem spare_before_cleanup {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∃ r ∈ prepared (table (hardImage f)), Matches (paddedSource f) r spare ∧ r.length = 3 := by
  have shape := padded_three width
  obtain ⟨r,used,signature⟩ := quotient_of_source_row shape (spare_in_source width)
  exact ⟨r,used,signature,(quotient_row_card shape used signature).trans (by decide)⟩

theorem spare_after_cleanup {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {r : Clause Nat}
    (used : r ∈ reduce (table (hardImage f))) : ¬ Matches (paddedSource f) r spare := by
  intro signature
  have inSpare : (0,true) ∈ spare := List.mem_cons_self
  obtain ⟨v,atR,origin⟩ := (matches_literal signature 0 true).mp inSpare
  have inCore : v ∈ (reduce (table (hardImage f))).vars := CNF.mem_vars.mpr ⟨r,used,true,atR⟩
  obtain ⟨opposing,found,hit⟩ := reduce_both (table (hardImage f)) v inCore false
  have before := (reduce_sublist _).subset found
  obtain ⟨s,fromSource,matchOpp⟩ := source_of_quotient_row (padded_three width) before
  have impossible := quotient_literal_survives matchOpp hit
  rw [origin] at impossible
  exact no_spare_negative width fromSource impossible

private theorem shifted_prefix_taut :
    SignedPropagationSubstitution.tautology
      ((pad OccurrenceBarrier.Connected.taut).relabel offset) = true := by decide

private theorem pad_relabel_set (r : Clause Nat) :
    ((pad r).relabel offset).toFinset = (r.relabel offset).toFinset := by
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨z,tail⟩⟩⟩ <;> simp [pad,Clause.relabel]

private theorem padded_other_small {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {s : Clause Nat} (used : s ∈ sourceCore (paddedSource f)) :
    s = spare ∨ s.toFinset.card ≤ 2 := by
  have atMostThree (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 := (width r hr).trans (by decide)
  obtain ⟨found,clean⟩ := List.mem_filter.mp used
  change s ∈ OccurrenceComponentCount.normalize (staging f) at found
  rw [staging_normalize atMostThree] at found
  rcases List.mem_cons.mp found with rfl | rest
  · simp [prefix_taut] at clean
  rcases List.mem_cons.mp rest with rfl | moved
  · exact Or.inl rfl
  obtain ⟨r,present,rfl⟩ := List.mem_map.mp moved
  rw [OccurrenceComponentCount.normalize,OccurrenceBarrier.Connected.paddedInput,List.map_cons] at present
  rcases List.mem_cons.mp present with rfl | extended
  · simp [shifted_prefix_taut] at clean
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp extended
  have someWidth : c.length ≤ 2 := by
    by_cases empty : f.any List.isEmpty = true
    · rw [OccurrenceBarrier.Connected.nonemptyInput,ite_eq_left empty] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · rw [OccurrenceBarrier.Connected.nonemptyInput,ite_eq_right empty] at hc
      exact width c hc
  apply Or.inr
  rw [pad_relabel_set]
  exact (List.toFinset_card_le _).trans (by simpa [Clause.relabel] using someWidth)

theorem padded_binary_answers {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    attempt (hardImage f) = some (TwoSAT.solve (reduce (table (hardImage f)))) := by
  have atMostThree (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 := (width r hr).trans (by decide)
  apply answers_on_width (raw_gate (padded_three atMostThree))
  intro r found
  have used := (reduce_sublist _).subset found
  obtain ⟨s,source,matched⟩ := source_of_quotient_row (padded_three atMostThree) used
  rcases padded_other_small width source with rfl | small
  · exact (spare_after_cleanup atMostThree found matched).elim
  · exact (quotient_row_card (padded_three atMostThree) used matched).trans_le small

private theorem normalize_of_three {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) :
    normalize f = OccurrenceBarrier.Connected.taut :: f := by
  have nonemptyRows : f.any List.isEmpty ≠ true := by
    intro empty
    obtain ⟨r,hr,nil⟩ := List.any_eq_true.mp empty
    have size := three r hr
    rw [List.isEmpty_iff.mp nil] at size
    contradiction
  have tail : f.map pad = f := by
    calc
      f.map pad = f.map id := List.map_congr_left (fun r used => by simp [pad,three r used])
      _ = f := List.map_id _
  rw [OccurrenceComponentCount.normalize,OccurrenceBarrier.Connected.paddedInput,
    OccurrenceBarrier.Connected.nonemptyInput,ite_eq_right nonemptyRows,List.map_cons,tail]
  rfl

private theorem connected_three (f : CNF Nat) :
    ∀ r ∈ PureSweep.connectedImage f,r.length = 3 :=
  fun r used => ((PureSweep.connectedImage_shape f).1 r used).1

private theorem connected_clean (f : CNF Nat) {r : Clause Nat} (used : r ∈ PureSweep.connectedImage f) :
    SignedPropagationSubstitution.tautology r = false := by
  have shape := (PureSweep.connectedImage_shape f).1 r used
  have clean := (GridBarrier.source_row shape.1 shape.2).2
  apply Bool.eq_false_iff.mpr
  intro taut
  obtain ⟨l,hit,opp⟩ := List.any_eq_true.mp taut
  exact clean ⟨l,List.mem_toFinset.mpr hit,List.mem_toFinset.mpr (List.contains_iff_mem.mp opp)⟩

def coupledImage (f : CNF Nat) : SignQuery := image (PureSweep.connectedImage f)

private abbrev coupledSource (f : CNF Nat) := normalize (PureSweep.connectedImage f)

private theorem coupled_three (f : CNF Nat) : ∀ r ∈ coupledSource f,r.length = 3 :=
  OccurrenceComponentCount.normalize_three (fun r used => (connected_three f r used).le)

theorem coupled_core (f : CNF Nat) : sourceCore (coupledSource f) = PureSweep.connectedImage f := by
  change sourceCore (normalize (PureSweep.connectedImage f)) = _
  rw [normalize_of_three (connected_three f)]
  unfold sourceCore
  rw [List.filter_cons,prefix_taut]
  change (PureSweep.connectedImage f).filter (fun r => !SignedPropagationSubstitution.tautology r) =
    PureSweep.connectedImage f
  exact List.filter_eq_self.mpr (fun r used => by rw [connected_clean f used]; rfl)

theorem coupled_quotient_both (f : CNF Nat) : PureSweep.BothSigns (prepared (table (coupledImage f))) := by
  apply quotient_both (coupled_three f)
  rw [coupled_core]
  exact PureSweep.connectedImage_both f

theorem coupled_quotient_hub (f : CNF Nat) :
    ∃ hub, HasHub (prepared (table (coupledImage f))) hub := by
  have star : HasHub (sourceCore (coupledSource f)) 0 := by
    rw [coupled_core]
    refine ⟨PureSweep.hub_occurs f,?_⟩
    intro v used
    obtain ⟨r,hr,left,right⟩ := ScopePadding.autarkyPad_hub _ _ used
    obtain ⟨⟨v',a⟩,vl,vr⟩ := support_mem.mp left
    obtain ⟨⟨hub,b⟩,hl,eq⟩ := support_mem.mp right
    dsimp only at vr eq
    exact ⟨r,hr,a,b,vr ▸ vl,eq ▸ hl⟩
  obtain ⟨w,_,connected⟩ := quotient_hub (coupled_three f) star
  exact ⟨w,connected⟩

theorem coupled_quotient_width (f : CNF Nat) :
    ∀ r ∈ prepared (table (coupledImage f)),r.length = 3 := by
  intro r used
  obtain ⟨s,fits,signature⟩ := source_of_quotient_row (coupled_three f) used
  rw [coupled_core] at fits
  have shape := (PureSweep.connectedImage_shape f).1 s fits
  exact (quotient_row_card (coupled_three f) used signature).trans (GridBarrier.source_row shape.1 shape.2).1

theorem quotient_no_small_autarky {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {limit : Nat}
    (lower : AutarkyWidth.NoSmallAutarky (sourceCore f) limit) :
    AutarkyWidth.NoSmallAutarky (rawQuotient f) limit := by
  classical
  intro assigned value live nonempty safe
  let names := assigned.image (parent f)
  have onVars {v : Nat} (vIn : v ∈ assigned) : v ∈ (rawQuotient f).vars :=
    List.mem_toFinset.mp (live vIn)
  have separate : Set.InjOn (parent f) (assigned : Set Nat) :=
    fun _ hv _ hw equal => quotient_parent_injective three (onVars hv) (onVars hw) equal
  let chosen (v : Nat) : Bool := if present : v ∈ names then
    value (Classical.choose (Finset.mem_image.mp present)) else false
  have agrees (v : Nat) (hv : v ∈ assigned) : chosen (parent f v) = value v := by
    have present : parent f v ∈ names := Finset.mem_image.mpr ⟨v,hv,rfl⟩
    have chosenAt := Classical.choose_spec (Finset.mem_image.mp present)
    change (if h : parent f v ∈ names then value (Classical.choose (Finset.mem_image.mp h))
      else false) = value v
    rw [dite_eq_left present]
    exact congrArg value (separate chosenAt.1 hv chosenAt.2)
  have assignedSource : names ⊆ (sourceCore f).vars.toFinset := by
    intro _ inImage
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp inImage
    obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp (onVars hv)
    obtain ⟨s,seen,m⟩ := source_of_quotient_row three used
    exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨s,seen,b,quotient_literal_survives m hit⟩)
  have safeSource : AutarkyWidth.Autarky (sourceCore f) names chosen := by
    intro s seen
    rintro ⟨⟨v,b⟩,used,assignedV⟩
    obtain ⟨r,hr,m⟩ := quotient_of_source_row three seen
    obtain ⟨w,hw,readW⟩ := (matches_literal m v b).mp used
    obtain ⟨u,hu,readU⟩ := Finset.mem_image.mp assignedV
    have wLive : w ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨r,hr,b,hw⟩
    have same := quotient_parent_injective three wLive (onVars hu) (readW.trans readU.symm)
    have assignedW : w ∈ assigned := same.symm ▸ hu
    obtain ⟨⟨x,c⟩,atR,assignedX,satisfied⟩ := safe r hr ⟨(w,b),hw,assignedW⟩
    exact ⟨(parent f x,c),quotient_literal_survives m atR,Finset.mem_image_of_mem _ assignedX,
      (agrees x assignedX).trans satisfied⟩
  have count := lower names chosen assignedSource (nonempty.image _) safeSource
  rwa [Finset.card_image_of_injOn separate] at count

theorem coupled_quotient_no_small_autarky (f : CNF Nat) :
    AutarkyWidth.NoSmallAutarky (prepared (table (coupledImage f))) (PureSweep.connectedImage f).length.log2 := by
  apply quotient_no_small_autarky (coupled_three f)
  rw [coupled_core]
  exact PureSweep.connectedImage_no_small_autarky f

theorem coupled_reduce_fixed (f : CNF Nat) :
    reduce (table (coupledImage f)) = prepared (table (coupledImage f)) :=
  PureSweep.prepare_of_both (coupled_quotient_both f)

private theorem fixed_of_wide {q : SignQuery} (checked : gate q (table q) = true)
    (kept : reduce (table q) = prepared (table q))
    (wide : ∃ r ∈ prepared (table q), 2 < r.length)
    (fallback : TightClosure.run q = none) : run q = none := by
  have notBinary : (prepared (table q)).all (fun r => decide (r.length ≤ 2)) ≠ true := by
    intro fits
    obtain ⟨r,used,width⟩ := wide
    exact (Nat.not_le_of_gt width) (of_decide_eq_true (List.all_eq_true.mp fits r used))
  have refused : attempt q = none := by
    rw [attempt,ite_eq_left checked,kept,decidePrepared,ite_eq_right notBinary]
  simpa [run,resume,refused] using fallback

theorem coupled_image_fixed (f : CNF Nat) : run (coupledImage f) = none := by
  apply fixed_of_wide (q := coupledImage f)
  · exact raw_gate (coupled_three f)
  · exact coupled_reduce_fixed f
  · obtain ⟨_,live,_⟩ := coupled_quotient_hub f
    obtain ⟨r,used,_,_⟩ := CNF.mem_vars.mp live
    exact ⟨r,used,(coupled_quotient_width f r used).symm ▸ (show 2 < 3 by decide)⟩
  · exact OccurrenceComponentCount.image_fixed (fun r used => (connected_three f r used).le)

theorem coupled_image_exact (f : CNF Nat) :
    Feasible (coupledImage f).2.1.toFinset (PairSaturation.options (coupledImage f)) ↔ f ∈ ThreeSAT :=
  (OccurrenceComponentCount.image_exact _).trans (PureSweep.connectedImage_sat f)

theorem coupled_image_poly : ComputableInPolyTime coupledImage encCNF encSignQuery :=
  (OccurrenceComponentCount.image_poly.comp PureSweep.connectedImage_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] coupledImage

theorem P_eq_NP_of_pure_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask encSignQuery encBool)
    (correct : ∀ q, run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : P inEncoding = NP inEncoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => ask (coupledImage f))
    (runtime.comp coupled_image_poly) (fun f => (correct _ (coupled_image_fixed f)).trans (coupled_image_exact f))
    inEncoding

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.PureCleanup
