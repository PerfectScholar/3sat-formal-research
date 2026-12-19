import ResidualInterfaceRepairs
import ResidualInterfaceUnitWork

/-! Charge the candidates of every offered cut, including candidates after a success. -/
namespace CanonicalResidual.InterfaceRepairs

open Finset Cslib Cslib.Complexity Cslib.Logic.PL InterfaceSplit

def decideWithRepairs (k cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let f := encode (Obligation.preprocess rows)
    solveUsing (choose cap) k cap (vars f).card f

theorem decideWithRepairs_correct (k cap : Nat) (rows : CNF Nat) : decideWithRepairs k cap rows = true ↔ rows ∈ ThreeSAT := by
  change decideWithRepairs k cap rows = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [decideWithRepairs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    solveUsing_correct (fun chosen => (choose_sound chosen).1),sat_encode,Obligation.preprocess_sat]

def nodeTrials (f : Key) : Nat :=
  ((seeds f).map fun (s,a,b) => (offers f (cone f a b s)).length).sum

theorem nodeTrials_le {f : Key} {w : Nat} (width : ∀ r ∈ f, r.card ≤ w) :
    nodeTrials f ≤ (2*(vars f).card^2)*(max 1 w) := by
  have h := List.sum_le_length_nsmul ((seeds f).map fun (s,a,b) => (offers f (cone f a b s)).length) (max 1 w) (by
    intro n included
    obtain ⟨⟨s,a,b⟩,_,rfl⟩ := List.mem_map.mp included
    exact offers_budget f _ w width)
  simpa only [nodeTrials,seed_count,List.length_map,nsmul_eq_mul,Nat.cast_id] using h

def trials (cap : Nat) : Nat → Key → Nat
  | 0, _ => 0
  | fuel+1, f => nodeTrials f + match choose cap f with
    | none => 0
    | some (g,h) => trials cap fuel g + trials cap fuel h

private theorem valid_width {f g h : Key} {cap w : Nat} (width : ∀ r ∈ f, r.card ≤ w)
    (accepted : choose cap f = some (g,h)) : (∀ r ∈ g, r.card ≤ w) ∧ ∀ r ∈ h, r.card ≤ w := by
  obtain ⟨⟨s,a,b⟩,_,chosen⟩ := List.exists_of_findSome?_eq_some accepted
  obtain ⟨⟨p,q⟩,_,cert⟩ := List.exists_of_findSome?_eq_some chosen
  obtain ⟨_,l,r⟩ := checkPair_found cert
  exact ⟨(InterfaceUnits.output_budget (Finset.filter_subset _ _) le_rfl width l).2,
    (InterfaceUnits.output_budget (Finset.filter_subset _ _) le_rfl width r).2⟩

theorem trials_le (cap fuel n w : Nat) (f : Key) (size : (vars f).card ≤ n) (width : ∀ r ∈ f, r.card ≤ w) :
    trials cap fuel f ≤ ((2*n^2)*(max 1 w))*((vars f).card+1) := by
  let price := (2*n^2)*(max 1 w)
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    have here : nodeTrials f ≤ price := (nodeTrials_le width).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)))
    change trials cap (fuel+1) f ≤ price*((vars f).card+1)
    cases picked : choose cap f with
    | none =>
      simp only [trials,picked,Nat.add_zero]
      exact here.trans (Nat.le_mul_of_pos_right _ (by omega))
    | some pair =>
      obtain ⟨g,h⟩ := pair
      obtain ⟨wG,wH⟩ := valid_width width picked
      have counts := (choose_sound picked).2
      have gSmall : (vars g).card ≤ n := by omega
      have hSmall : (vars h).card ≤ n := by omega
      simp only [trials,picked]
      calc
        _ ≤ price + (price*((vars g).card+1) + price*((vars h).card+1)) :=
          Nat.add_le_add here (Nat.add_le_add (ih g gSmall wG) (ih h hSmall wH))
        _ = price*(1+(((vars g).card+1)+((vars h).card+1))) := by simp only [Nat.mul_add,Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem root_trials (cap : Nat) (f : Key) (w : Nat) (width : ∀ r ∈ f, r.card ≤ w) :
    trials cap (vars f).card f ≤ (2*(vars f).card^2)*(max 1 w)*((vars f).card+1) :=
  trials_le cap _ _ w f le_rfl width

end CanonicalResidual.InterfaceRepairs

#print axioms CanonicalResidual.InterfaceRepairs.decideWithRepairs_correct
#print axioms CanonicalResidual.InterfaceRepairs.root_trials
