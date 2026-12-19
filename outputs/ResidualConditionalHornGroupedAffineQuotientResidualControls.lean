import ResidualConditionalHornGroupedAffineQuotientResidual
import ResidualConditionalHornGroupedAffineQuotientExactControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

def focus : Row := [(4,true),(5,true)]
def guard : Row := [(4,true),(5,true),(3,true)]

def common : Rows :=
  AffineCertificate.rows (0,1,3,true) ++ AffineCertificate.rows (0,1,2,true) ++ [guard]

def openTail : Row := [(6,true),(7,true),(8,true)]
def raw : Rows := common ++ [openTail]

def hornRules : Rows :=
  [ [(6,false),(7,false),(8,true)]
  , [(6,false),(7,false),(9,true)]
  , [(8,false),(9,false),(10,true)]
  , [(8,false),(10,false)] ]

def hornConflict : Rows :=
  [[(11,true)],[(11,false),(6,true)],[(11,false),(7,true)]] ++ hornRules

def rawBad : Rows := common ++ hornConflict ++ [[(4,false)],[(5,false)]]

def rawEarly : Rows := common ++ [[(6,true)],[(7,true)]] ++ hornRules ++ [[(4,false)],[(5,false)]]

def body (f : Rows) : Rows := full f (layouts f) focus ++ binary f

theorem positive_needs_both :
    inspect (AffineCertificate.extract raw) (body raw) = none ∧
    Orientation.decideHorn (body raw) = none ∧
    (summary (AffineCertificate.extract raw) (body raw)).2 = [openTail] ∧
    inspectWith Orientation.decideHorn (AffineCertificate.extract raw) (body raw) = some true := by
  decide +kernel

theorem direct_units_close_early :
    inspect (AffineCertificate.extract rawEarly) (body rawEarly) = some false := by decide +kernel

private theorem negative_base : inspect (AffineCertificate.extract rawBad) (body rawBad) = none := by
  decide +kernel

private theorem negative_unoriented : Orientation.decideHorn (body rawBad) = none := by
  decide +kernel

private theorem negative_bridged :
    inspectWith Orientation.decideHorn (AffineCertificate.extract rawBad) (body rawBad) = some false := by
  decide +kernel

theorem negative_needs_both :
    inspect (AffineCertificate.extract rawBad) (body rawBad) = none ∧
    Orientation.decideHorn (body rawBad) = none ∧
    inspectWith Orientation.decideHorn (AffineCertificate.extract rawBad) (body rawBad) = some false :=
  ⟨negative_base,negative_unoriented,negative_bridged⟩

private theorem focus_offered {f : Rows} (seen : guard ∈ f) : focus ∈ heads (layouts f) :=
  head_offered (a := (4,true)) (b := (5,true)) (l := (3,true)) seen

private theorem widthPositive : raw.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel

attribute [local irreducible] scanWith in
theorem raw_accepted : solve raw = some true := by
  have positive : (focus,some true) ∈ scanWith Orientation.decideHorn (setup raw) :=
    offers (focus_offered (by decide +kernel)) positive_needs_both.2.2.2
  have hasSat : (scanWith Orientation.decideHorn (setup raw)).any accepts = true :=
    List.any_eq_true.mpr ⟨_,positive,rfl⟩
  have routeDone : route raw (binary raw) (scanWith Orientation.decideHorn (setup raw)) = some true :=
    ite_eq_left hasSat
  have done : attemptWith Orientation.decideHorn raw = some true := by
    unfold attemptWith
    rw [ite_eq_left widthPositive]
    exact routeDone
  exact congrArg (fun v : Option Bool => v.orElse (fun _ => Compact.solve raw)) done

private def frame : Rows := [focus,[(4,false)],[(5,false)]]

private theorem seed_in {ask : Rows → Option Bool} {f : Rows} {r : Row} (seen : r ∈ binary f) :
    r ∈ updatedWith ask f := List.mem_append_left _ seen

attribute [local irreducible] scanWith in
private theorem frame_subset : frame ⊆ updatedWith Orientation.decideHorn rawBad := by
  have negative : (focus,some false) ∈ scanWith Orientation.decideHorn (setup rawBad) :=
    offers (focus_offered (by decide +kernel)) negative_needs_both.2.2
  have headIn : focus ∈ updatedWith Orientation.decideHorn rawBad :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨negative,rfl⟩,rfl⟩)
  intro r used
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact headIn
  · exact seed_in (by decide +kernel)
  · exact seed_in (by decide +kernel)

private theorem rejects_superset {g : Rows} (larger : frame ⊆ g) : TwoSAT.solve g = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
  have tiny : frame.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (larger hr))
  have fit : ∀ r ∈ frame,r.length ≤ 2 := by decide +kernel
  have dead : TwoSAT.solve frame = false := by decide +kernel
  exact Bool.false_ne_true (dead.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨fit,⟨a,tiny⟩⟩))

theorem raw_refuted : solve rawBad = some false :=
  solves_of_binary_refutation horn_sound (by decide +kernel) (rejects_superset frame_subset)

private theorem tail_separates : ∀ l ∈ openTail, ∃ a : Nat → Bool, raw.eval a = true ∧
    ∀ k ∈ openTail,k ≠ l → a k.1 = !k.2 := by
  intro l used
  simp only [openTail,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨(76 : Nat).testBit,by decide +kernel,by decide +kernel⟩
  · exact ⟨(140 : Nat).testBit,by decide +kernel,by decide +kernel⟩
  · exact ⟨(268 : Nat).testBit,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 48000 in
private theorem no_positive_vote : (scan (setup raw)).any accepts = false := by decide +kernel

private theorem earlier_denials_none : Quotient.attempt raw = none := by
  have witness : raw.eval (76 : Nat).testBit = true := by decide +kernel
  have stays : openTail ∈ remaining raw (updated (setup raw)) :=
    ExactCofactor.Controls.persists_under_binary_consequences (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (learned_width raw) (fun _ => learned_sound) tail_separates
  have yes : TwoSAT.solve (updated (setup raw)) = true := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨learned_width raw,⟨_,learned_sound witness⟩⟩
  have inReduced : openTail ∈ reduced raw (updated (setup raw)) := List.mem_append_right _ stays
  have wider : ¬ (reduced raw (updated (setup raw))).all (fun r => decide (r.length ≤ 2)) = true :=
    fun h => (by decide : ¬ openTail.length ≤ 2) (of_decide_eq_true (List.all_eq_true.mp h _ inReduced))
  unfold Quotient.attempt
  rw [ite_eq_left widthPositive,finish,ite_eq_left yes]
  exact ite_eq_right wider

theorem earlier_attempt_none : ExactCofactor.attempt raw = none := by
  simp only [ExactCofactor.attempt_eq,no_positive_vote,Bool.and_false,Bool.false_eq_true,ite_false,
    earlier_denials_none]

theorem previous_positive_retained : solve ExactCofactor.Controls.raw = some true :=
  solve_retains ExactCofactor.Controls.raw_accepted

theorem previous_negative_retained : solve Quotient.Controls.raw = some false :=
  solve_retains ExactCofactor.Controls.earlier_refutation_retained

#print axioms positive_needs_both
#print axioms direct_units_close_early
#print axioms negative_needs_both
#print axioms raw_accepted
#print axioms raw_refuted
#print axioms earlier_attempt_none
#print axioms previous_positive_retained
#print axioms previous_negative_retained

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.Controls
