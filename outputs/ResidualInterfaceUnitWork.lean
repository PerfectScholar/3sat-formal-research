import ResidualInterfaceUnitSide

/-! Audit every unit sweep offered by the recursive interface schedule. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib.Logic.PL Phase InterfaceSplit ForwardKnowledge

def examinations (f : Key) : Nat :=
  let rules := program f
  let p := SignedPlan.plan f
  sweeps rules ((heads rules \ p).card) p * rules.length

def trial_examinations (f : Key) (L : Finset Nat) : Nat :=
  examinations (localKey f L) + examinations (localKey f (vars f \ L))

private theorem local_exams {f : Key} (L : Finset Nat) {m w : Nat} (size : f.card ≤ m)
    (width : ∀ r ∈ f, r.card ≤ w) : examinations (localKey f L) ≤ (m*w)^2 := by
  have sub : localKey f L ⊆ f := Finset.filter_subset _ _
  exact (examinations_width _ _ w (fun r hr => width r (sub hr))).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans size)) _)

private theorem trial_exams_le {f : Key} (L : Finset Nat) {m w : Nat} (size : f.card ≤ m)
    (width : ∀ r ∈ f, r.card ≤ w) : trial_examinations f L ≤ 2*(m*w)^2 := by
  rw [two_mul]
  exact Nat.add_le_add (local_exams _ size width) (local_exams _ size width)

def node_examinations (f : Key) : Nat :=
  ((seeds f).map fun (s,a,b) => trial_examinations f (cone f a b s)).sum

private theorem node_exams_le {f : Key} {m w : Nat} (size : f.card ≤ m) (width : ∀ r ∈ f, r.card ≤ w) :
    node_examinations f ≤ 2*(m*w)^2*(seeds f).length := by
  unfold node_examinations
  have total := List.sum_le_length_nsmul ((seeds f).map fun (s,a,b) => trial_examinations f (cone f a b s))
    (2*(m*w)^2) (by
      intro v found
      obtain ⟨⟨s,a,b⟩,_,rfl⟩ := List.mem_map.mp found
      exact trial_exams_le _ size width)
  simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using total

theorem output_budget {q f out : Key} {p : Row} {cap : Nat} {m w : Nat} (sub : q ⊆ f)
    (size : f.card ≤ m) (width : ∀ r ∈ f, r.card ≤ w) (cert : Phase.check cap q p = some out) :
    out.card ≤ m ∧ ∀ r ∈ out, r.card ≤ w := by
  unfold Phase.check at cert
  dsimp only at cert
  split at cert
  · obtain rfl := Option.some.inj cert
    have inside := Separator.compact_subset cap (restrictPlan q p)
    have card : (restrictPlan q p).card ≤ q.card := by
      unfold restrictPlan
      exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine ⟨(Finset.card_le_card inside).trans (card.trans ((Finset.card_le_card sub).trans size)),?_⟩
    intro r found
    obtain ⟨c,hc,_,rfl⟩ := mem_restrictPlan.mp (inside found)
    exact (Finset.card_filter_le _ _).trans (width c (sub hc))
  · contradiction

def scheduled (cap : Nat) : Nat → Key → Nat
  | 0, _ => 0
  | fuel+1, f => node_examinations f +
    match chooseWith marks cap f with
    | none => 0
    | some (g,h) => scheduled cap fuel g + scheduled cap fuel h

theorem scheduled_le (cap fuel : Nat) (f : Key) (m w : Nat) (size : f.card ≤ m)
    (width : ∀ r ∈ f, r.card ≤ w) :
    scheduled cap fuel f ≤ 2*(m*w)^2 * scansWith marks cap fuel f := by
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    have here := node_exams_le size width
    cases picked : chooseWith marks cap f with
    | none => simpa only [scheduled,scansWith,picked,Nat.add_zero] using here
    | some pair =>
      obtain ⟨g,h⟩ := pair
      obtain ⟨⟨s,a,b⟩,_,found⟩ := List.exists_of_findSome?_eq_some picked
      obtain ⟨_,left,right⟩ := trialWith_certs found
      obtain ⟨mG,wG⟩ := output_budget (Finset.filter_subset _ _) size width left
      obtain ⟨mH,wH⟩ := output_budget (Finset.filter_subset _ _) size width right
      have future := Nat.add_le_add (ih g mG wG) (ih h mH wH)
      simpa only [scheduled,scansWith,picked,Nat.mul_add,Nat.add_assoc] using Nat.add_le_add here future

theorem root_examinations (cap : Nat) (f : Key) (w : Nat) (width : ∀ r ∈ f, r.card ≤ w) :
    scheduled cap (vars f).card f ≤ 2*(f.card*w)^2 * (2*(vars f).card^2*((vars f).card+1)) :=
  (scheduled_le cap _ f f.card w le_rfl width).trans (Nat.mul_le_mul_left _ (root_scans cap f))

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.root_examinations
