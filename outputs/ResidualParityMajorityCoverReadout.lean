import ResidualParityMajorityCover
import ResidualAffineSharedSplitObstruction

namespace CanonicalResidual.ParityMajorityCover.Readout

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (bitEquiv)
open BoundaryStates (MajorityClosed majority)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.AffineSharedElimination (Batch)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit

open scoped BigOperators

set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

abbrev Slots (xs : List Nat) := ↥xs.toFinset

def observe (xs : List Nat) (v : Nat) (a : Nat → Bool) : Word (Option (Slots xs)) :=
  fun i => a (i.elim v Subtype.val)

def project (xs : List Nat) (v : Nat) (P : (Nat → Bool) → Prop)
    (x : Word (Option (Slots xs))) : Prop :=
  ∃ a, P a ∧ observe xs v a = x

theorem project_majority (xs : List Nat) (v : Nat) {P : (Nat → Bool) → Prop}
    (closed : MajorityClosed P) : MajorityClosed (project xs v P) := by
  rintro x y z ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ ⟨c,hc,hz⟩
  subst x y z
  exact ⟨fun i => majority (a i) (b i) (c i),closed a b c ha hb hc,rfl⟩

private theorem tails (xs : List Nat) (unique : xs.Nodup) (a : Nat → Bool) :
    tally (fun i : Slots xs => a i.val) = bitEquiv.symm (parity xs a) := by
  unfold tally parity
  rw [Finset.sum_coe_sort xs.toFinset (fun j => bitEquiv.symm (a j))]
  rw [map_list_sum,List.map_map,← List.sum_toFinset _ unique]
  rfl

private theorem head_value {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    {a : Nat → Bool} (ha : p.1.Holds a) :
    a v = parity (freeSupport p ⟨[v],false⟩) a + phaseShift p ⟨[v],false⟩ := by
  have h := reduced_exact probe ha
  change a v + (0 : Bool) = _ at h
  simpa only [add_zero] using h

theorem observe_tally {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    {a : Nat → Bool} (ha : p.1.Holds a) :
    tally (observe (freeSupport p ⟨[v],false⟩) v a) = bitEquiv.symm (phaseShift p ⟨[v],false⟩) := by
  rw [tally_option]
  change bitEquiv.symm (a v) + tally (fun i : Slots (freeSupport p ⟨[v],false⟩) => a i.val) = _
  rw [tails _ (variables_nodup p _) a,head_value probe ha,← map_add]
  congr 1
  have cancel (x c : Bool) : x + c + x = c := by cases x <;> cases c <;> decide
  exact cancel _ _

theorem observe_complete {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) {x : Word (Option (Slots (freeSupport p ⟨[v],false⟩)))}
    (hx : tally x = bitEquiv.symm (phaseShift p ⟨[v],false⟩)) :
    ∃ a, p.1.Holds a ∧ observe (freeSupport p ⟨[v],false⟩) v a = x := by
  let row : Eqn := ⟨[v],false⟩
  let xs := freeSupport p row
  let d (i : Nat) := if hi : i ∈ xs.toFinset then x (some ⟨i,hi⟩) else false
  obtain ⟨a,ha,read⟩ := variables_jointly_free p live d
  refine ⟨a,ha,?_⟩
  let u : {y : Word (Option (Slots xs)) // tally y = bitEquiv.symm (phaseShift p row)} :=
    ⟨observe xs v a,observe_tally probe ha⟩
  let w : {y : Word (Option (Slots xs)) // tally y = bitEquiv.symm (phaseShift p row)} := ⟨x,hx⟩
  have tailsAgree : sliceEquiv (Slots xs) _ u = sliceEquiv (Slots xs) _ w := by
    funext i
    change a i.val = x (some i)
    have fixed := read row i.val (List.mem_toFinset.mp i.property)
    exact fixed.trans (dite_eq_left i.property)
  exact congrArg (fun s => s.val) ((sliceEquiv (Slots xs) _).injective tailsAgree)

/-- Every model of the affine board must be accounted for by at least one part. -/
theorem readout_cover_lower {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) {I : Type} [Fintype I]
    (branches : I → (Nat → Bool) → Prop)
    (sound : ∀ i a, branches i a → p.1.Holds a)
    (cover : ∀ a, p.1.Holds a → ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) :
    2 ^ ((freeSupport p ⟨[v],false⟩).length / 2) ≤ Fintype.card I := by
  let xs := freeSupport p ⟨[v],false⟩
  let images := fun i => project xs v (branches i)
  have fits (i) (x) (h : images i x) : tally x = bitEquiv.symm (phaseShift p ⟨[v],false⟩) := by
    obtain ⟨a,ha,rfl⟩ := h
    exact observe_tally probe (sound i a ha)
  have fills (x : Word (Option (Slots xs))) (h : tally x = bitEquiv.symm (phaseShift p ⟨[v],false⟩)) :
      ∃ i, images i x := by
    obtain ⟨a,ha,read⟩ := observe_complete probe live h
    obtain ⟨i,hit⟩ := cover a ha
    exact ⟨i,a,hit,read⟩
  have limit := parity_cover_lower images _ fits fills (fun i => project_majority xs v (closed i))
  have width : Fintype.card (Slots xs) = xs.length := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup (variables_nodup p _)]
  rwa [width] at limit

theorem readout_binary_cover_lower {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) {I V : Type} [Fintype I]
    (branches : I → (Nat → Bool) → Prop)
    (sound : ∀ i a, branches i a → p.1.Holds a)
    (cover : ∀ a, p.1.Holds a → ∃ i, branches i a)
    (binary : ∀ i, ∃ (f : CNF V) (keep : Nat → V), (∀ r ∈ f, r.length ≤ 2) ∧
      ∀ a, branches i a ↔ ∃ u : V → Bool, f.eval u = true ∧ ∀ j, u (keep j) = a j) :
    2 ^ ((freeSupport p ⟨[v],false⟩).length / 2) ≤ Fintype.card I := by
  apply readout_cover_lower probe live branches sound cover
  intro i
  obtain ⟨f,keep,width,exact'⟩ := binary i
  exact projected_twoCNF_majority f width keep exact'

theorem readout_bit_depth_lower {p : Batch} {v : Nat} (probe : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (k : Nat) (branches : Word (Fin k) → (Nat → Bool) → Prop)
    (sound : ∀ i a, branches i a → p.1.Holds a)
    (cover : ∀ a, p.1.Holds a → ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) :
    (freeSupport p ⟨[v],false⟩).length / 2 ≤ k := by
  have h := readout_cover_lower probe live branches sound cover closed
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp h

end CanonicalResidual.ParityMajorityCover.Readout
