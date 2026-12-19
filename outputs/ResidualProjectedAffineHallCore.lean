import ResidualSemanticSupportChoiceMatchingLayout
import CslibFrontier.Logics.Propositional.CSP.Affine
import Mathlib.Combinatorics.Hall.Basic

/-! A tight Hall subfamily contains every possible affine consequence of a matchable CNF. -/
namespace CanonicalResidual.CNFPinHall.AffineHallCore

open Cslib.Logic.PL Finset
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3200000

abbrev Index (f : CNF Nat) := Fin f.length

def names (c : Clause Nat) : List Nat := c.map Prod.fst

def choices (c : Clause Nat) (blocked : Option Nat) : List ChoiceMatching.Choice :=
  ((names c).filter fun v => !(some v == blocked)).map fun v => (0,v,false)

def matchRows (p : CNF Nat × Option Nat) : ChoiceMatching.Lists := p.1.map fun c => choices c p.2

def canMatch (p : CNF Nat × Option Nat) : Bool := ChoiceMatching.decideMatch (matchRows p)

def Matching (f : CNF Nat) (blocked : Option Nat) : Prop :=
  ∃ pick : Index f → Nat, Function.Injective pick ∧
    ∀ i, pick i ∈ names f[i.val] ∧ some (pick i) ≠ blocked

theorem canMatch_exact (f : CNF Nat) (blocked : Option Nat) :
    canMatch (f,blocked) = true ↔ Matching f blocked := by
  rw [canMatch,ChoiceMatching.decideMatch_exact]
  let move : Index f ≃ Fin (matchRows (f,blocked)).length := finCongr (by simp [matchRows])
  have atIndex (i : Index f) : (matchRows (f,blocked))[(move i).val] = choices f[i.val] blocked := by
    simp only [matchRows,List.getElem_map]
    rfl
  have eligible (i : Index f) (c : ChoiceMatching.Choice) :
      c ∈ choices f[i.val] blocked ↔ ∃ v ∈ names f[i.val], some v ≠ blocked ∧ (0,v,false) = c := by
    simp [choices,and_assoc]
  constructor
  · rintro ⟨pick,inj,live⟩
    have hits (i : Index f) := (eligible i _).mp (atIndex i ▸ live (move i))
    refine ⟨fun i => (pick (move i)).2.1,?_,?_⟩
    · intro i j eq
      obtain ⟨v,_,_,hv⟩ := hits i
      obtain ⟨w,_,_,hw⟩ := hits j
      apply move.injective (inj ?_)
      change (pick (move i)).2.1 = (pick (move j)).2.1 at eq
      rw [← hv,← hw] at eq ⊢
      exact congrArg (fun u : Nat => (0,u,false)) eq
    · intro i
      obtain ⟨v,here,apart,eq⟩ := hits i
      change (pick (move i)).2.1 ∈ names f[i.val] ∧ some (pick (move i)).2.1 ≠ blocked
      rw [← eq]
      exact ⟨here,apart⟩
  · rintro ⟨pick,inj,live⟩
    refine ⟨fun i => (0,pick (move.symm i),false),?_,?_⟩
    · intro i j eq
      exact move.symm.injective (inj (congrArg (fun c : ChoiceMatching.Choice => c.2.1) eq))
    · intro i
      obtain ⟨j,rfl⟩ := move.surjective i
      change (0,pick (move.symm (move j)),false) ∈ (matchRows (f,blocked))[(move j).val]
      rw [move.symm_apply_apply,atIndex]
      exact (eligible j _).mpr ⟨_,(live j).1,(live j).2,rfl⟩

def unavoidable (f : CNF Nat) (v : Nat) : Bool := !canMatch (f,some v)

theorem unavoidable_exact (f : CNF Nat) (v : Nat) :
    unavoidable f v = true ↔ ¬ Matching f (some v) := by
  simp [unavoidable,← canMatch_exact]

def keep (f : CNF Nat) (c : Clause Nat) : Bool := (names c).all (unavoidable f)

def core (f : CNF Nat) : CNF Nat := f.filter (keep f)

def neighbors (f : CNF Nat) (s : Finset (Index f)) : Finset Nat :=
  s.biUnion fun i => (names f[i.val]).toFinset

def Tight (f : CNF Nat) (s : Finset (Index f)) : Prop := (neighbors f s).card = s.card

private theorem neighbors_filter (f : CNF Nat) (s : Finset (Index f)) (v : Nat) :
    (s.biUnion fun i => ((names f[i.val]).toFinset).erase v) = (neighbors f s).erase v := by
  ext w
  simp only [Finset.mem_biUnion,Finset.mem_erase,neighbors]
  constructor
  · rintro ⟨i,hi,apart,hw⟩
    exact ⟨apart,i,hi,hw⟩
  · rintro ⟨apart,i,hi,hw⟩
    exact ⟨i,hi,apart,hw⟩

theorem hall_plain (f : CNF Nat) : Matching f none ↔ ∀ s, s.card ≤ (neighbors f s).card := by
  unfold neighbors
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : Index f => (names f[i.val]).toFinset)]
  simp [Matching]

private theorem hall_omit (f : CNF Nat) (v : Nat) :
    Matching f (some v) ↔ ∀ s, s.card ≤ ((neighbors f s).erase v).card := by
  simp only [← neighbors_filter,Finset.all_card_le_biUnion_card_iff_exists_injective]
  simp only [Matching,Finset.mem_erase,List.mem_toFinset,ne_eq,Option.some.injEq]
  exact exists_congr (fun _ => and_congr_right' (forall_congr' (fun _ => and_comm)))

/-- A variable is unavoidable exactly when it belongs to a tight Hall neighborhood. -/
theorem unavoidable_iff_tight {f : CNF Nat} (matched : Matching f none) (v : Nat) :
    unavoidable f v = true ↔ ∃ s, Tight f s ∧ v ∈ neighbors f s := by
  have hall := (hall_plain f).mp matched
  rw [unavoidable_exact,hall_omit]
  push Not
  refine exists_congr (fun s => ?_)
  have enough := hall s
  by_cases live : v ∈ neighbors f s
  · have count := card_erase_add_one live
    simp only [Tight,live,and_true]
    omega
  · simp [Tight,live,not_lt.mpr enough]

private theorem image_tight {f : CNF Nat} {s : Finset (Index f)} (tight : Tight f s)
    {pick : Index f → Nat} (inj : Function.Injective pick) (well : ∀ i, pick i ∈ names f[i.val]) :
    s.image pick = neighbors f s := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr (well i)⟩
  · rw [Finset.card_image_of_injective _ inj]
    exact Nat.le_of_eq tight

theorem chosen_unavoidable_iff_keep {f : CNF Nat} {pick : Index f → Nat} (inj : Function.Injective pick)
    (well : ∀ i, pick i ∈ names f[i.val]) (i : Index f) :
    unavoidable f (pick i) = true ↔ keep f f[i.val] = true := by
  constructor
  · intro fixed
    have matched : Matching f none := ⟨pick,inj,fun j => ⟨well j,by simp⟩⟩
    obtain ⟨s,tight,inside⟩ := (unavoidable_iff_tight matched _).mp fixed
    rw [← image_tight tight inj well] at inside
    obtain ⟨j,hj,equal⟩ := Finset.mem_image.mp inside
    have hi : i ∈ s := inj equal ▸ hj
    apply List.all_eq_true.mpr
    intro v hv
    exact (unavoidable_iff_tight matched v).mpr ⟨s,tight,Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hv⟩⟩
  · intro retained
    exact List.all_eq_true.mp retained _ (well i)

def retainedIndices (f : CNF Nat) : Finset (Index f) :=
  Finset.univ.filter (fun i => keep f f[i.val] = true)

/-- The retained rows are the greatest tight set, even if tight sets overlap. -/
theorem retained_greatest {f : CNF Nat} (matched : Matching f none) :
    Tight f (retainedIndices f) ∧ ∀ s, Tight f s → s ⊆ retainedIndices f := by
  have into (s : Finset (Index f)) (tight : Tight f s) : s ⊆ retainedIndices f := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.all_eq_true.mpr (fun v hv => ?_)⟩
    exact (unavoidable_iff_tight matched _).mpr ⟨s,tight,Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hv⟩⟩
  refine ⟨?_,into⟩
  have hall := (hall_plain f).mp matched (retainedIndices f)
  obtain ⟨pick,inj,well⟩ := id matched
  have imageCovers : neighbors f (retainedIndices f) ⊆ (retainedIndices f).image pick := by
    intro v hv
    obtain ⟨i,inside,used⟩ := Finset.mem_biUnion.mp hv
    have forced := List.all_eq_true.mp (Finset.mem_filter.mp inside).2 v (List.mem_toFinset.mp used)
    obtain ⟨s,tight,known⟩ := (unavoidable_iff_tight matched v).mp forced
    rw [← image_tight tight inj (fun j => (well j).1)] at known
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp known
    exact Finset.mem_image.mpr ⟨j,into s tight hj,rfl⟩
  have small := Finset.card_le_card imageCovers
  rw [Finset.card_image_of_injective _ inj] at small
  exact Nat.le_antisymm small hall

theorem eval_eq_of_names {c : Clause Nat} {a b : Nat → Bool}
    (agree : ∀ v ∈ names c, b v = a v) : c.eval b = true ↔ c.eval a = true := by
  simp only [Clause.eval_eq_true_iff]
  refine exists_congr (fun l => and_congr_right (fun hl => ?_))
  rw [agree l.1 (List.mem_map_of_mem hl)]

/-- Set the distinct representatives of enabled rows and leave every other name alone. -/
theorem assign_picks {f : CNF Nat} {pick : Index f → Nat} (inj : Function.Injective pick)
    (well : ∀ i, pick i ∈ names f[i.val]) (enabled : Index f → Prop) (a : Nat → Bool) :
    ∃ b, (∀ v, (∀ i, pick i = v → ¬ enabled i) → b v = a v) ∧ ∀ i, enabled i → f[i.val].eval b = true := by
  classical
  have sign (i : Index f) : ∃ bit : Bool, (pick i,bit) ∈ f[i.val] := by
    obtain ⟨⟨v,p⟩,hl,rfl⟩ := List.mem_map.mp (well i)
    exact ⟨p,hl⟩
  let b (v : Nat) := if h : ∃ i, pick i = v ∧ enabled i then (sign h.choose).choose else a v
  have same (v : Nat) (need : ∀ i, pick i = v → ¬ enabled i) : b v = a v := by
    have none : ¬ ∃ i, pick i = v ∧ enabled i := by
      rintro ⟨i,eq,active⟩
      exact need i eq active
    simp [b,none]
  refine ⟨b,same,?_⟩
  intro i active
  have use : ∃ j, pick j = pick i ∧ enabled j := ⟨i,rfl,active⟩
  have owner : use.choose = i := inj use.choose_spec.1
  have bit : b (pick i) = (sign i).choose := by
    simp only [b,dite_eq_left use,owner]
  exact (Clause.eval_eq_true_iff ..).mpr ⟨_,(sign i).choose_spec,bit⟩

/-- Repair every discarded row while holding the unavoidable variables fixed. -/
theorem repair (f : CNF Nat) (matched : Matching f none) (a : Nat → Bool) :
    ∃ b, (∀ v, unavoidable f v = true → b v = a v) ∧
      ∀ c ∈ f, keep f c = false → c.eval b = true := by
  obtain ⟨pick,inj,well⟩ := matched
  have inRow (i : Index f) := (well i).1
  obtain ⟨b,same,restored⟩ := assign_picks inj inRow (fun i => keep f f[i.val] = false) a
  refine ⟨b,?_,?_⟩
  · intro v need
    apply same v
    rintro i rfl removed
    have retained := (chosen_unavoidable_iff_keep inj inRow i).mp need
    rw [removed] at retained
    contradiction
  · intro c hc removed
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
    exact restored ⟨k,hk⟩ removed

theorem core_projection_exact {f : CNF Nat} (matched : Matching f none) (a : Nat → Bool) :
    (core f).eval a = true ↔ ∃ b, f.eval b = true ∧ ∀ v, unavoidable f v = true → b v = a v := by
  constructor
  · intro holds
    obtain ⟨b,agrees,removed⟩ := repair f matched a
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun c hc => ?_),agrees⟩
    cases hk : keep f c with
    | false => exact removed c hc hk
    | true =>
      have done := (CNF.eval_eq_true_iff ..).mp holds c (List.mem_filter.mpr ⟨hc,hk⟩)
      exact (eval_eq_of_names (fun v hv => agrees v (List.all_eq_true.mp hk v hv))).mpr done
  · rintro ⟨b,model,agrees⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨inF,retained⟩ := List.mem_filter.mp hc
    exact (eval_eq_of_names (fun v hv => agrees v (List.all_eq_true.mp retained v hv))).mp
      ((CNF.eval_eq_true_iff ..).mp model c inF)

#print axioms unavoidable_iff_tight
#print axioms chosen_unavoidable_iff_keep
#print axioms retained_greatest
#print axioms core_projection_exact

end CanonicalResidual.CNFPinHall.AffineHallCore
