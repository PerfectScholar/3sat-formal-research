import ResidualSignedChoiceCapacity
import AffineConditionalSyndromeMatchedFibreNative
import Mathlib.Data.List.NodupEquivFin

/-! Reserving the signs of the shared representatives leaves an ordinary matching problem. -/
namespace CanonicalResidual.SignedChoice

open Cslib.Logic.PL
open ChoiceCapacity (Valid Matching used)
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (HasRepresentatives matched matched_exact)

set_option maxHeartbeats 950000

abbrev Pins := List (Literal Nat)

def names (pins : Pins) : List Nat := pins.map Prod.fst
def served (pins : Pins) (r : Clause Nat) : Bool := pins.any r.contains
def pending (f : CNF Nat) (pins : Pins) : CNF Nat := f.filter (fun r => !served pins r)
def visible (pins : Pins) (r : Clause Nat) : Clause Nat := r.filter (fun l => !(names pins).contains l.1)
def residual (f : CNF Nat) (pins : Pins) : CNF Nat := (pending f pins).map (visible pins)

def verifies (f : CNF Nat) (pins : Pins) : Bool :=
  ((names pins).dedup.length == (names pins).length) && matched (residual f pins)

theorem verifies_iff (f : CNF Nat) (pins : Pins) :
    verifies f pins = true ↔ (names pins).Nodup ∧ HasRepresentatives (residual f pins) := by
  rw [verifies,Bool.and_eq_true,matched_exact,beq_iff_eq,List.nodup_iff_length_dedup_eq]

theorem served_exact (pins : Pins) (r : Clause Nat) : served pins r = true ↔ ∃ l ∈ pins,l ∈ r := by
  simp [served,List.any_eq_true]

theorem visible_exact {r : Clause Nat} {pins : Pins} {l : Literal Nat} :
    l ∈ visible pins r ↔ l ∈ r ∧ l.1 ∉ names pins := by
  simp [visible,List.mem_filter]

theorem pending_exact {f : CNF Nat} {r : Clause Nat} {pins : Pins} :
    r ∈ pending f pins ↔ r ∈ f ∧ served pins r = false := by
  simp [pending,List.mem_filter]

private theorem matched_model {f : CNF Nat} (witness : HasRepresentatives f) : f.Satisfiable := by
  classical
  obtain ⟨pickName,unique,offered⟩ := witness
  have offers (i : RowIndex f) : ∃ l ∈ f[i.val], l.1 = pickName i := List.mem_map.mp (offered i)
  choose pick listed same using offers
  apply (selection_iff_sat f).mp
  exact ⟨pick,listed,fun i j apart clash => apart (unique ((same i).symm.trans (clash.1.trans (same j))))⟩

theorem verifies_sound {f : CNF Nat} {pins : Pins} (accepted : verifies f pins = true) : f.Satisfiable := by
  classical
  obtain ⟨unique,covered⟩ := (verifies_iff ..).mp accepted
  obtain ⟨b,solved⟩ := matched_model covered
  let a (v : Nat) := if h : ∃ l ∈ pins, l.1 = v then (Classical.choose h).2 else b v
  have pinTruth {l : Literal Nat} (used : l ∈ pins) : a l.1 = l.2 := by
    have found : ∃ m ∈ pins,m.1 = l.1 := ⟨l,used,rfl⟩
    obtain ⟨present,eq⟩ := Classical.choose_spec found
    have same := (List.nodup_map_iff_inj_on (unique.of_map _)).mp unique _ present _ used eq
    unfold a
    rw [dite_eq_left found,same]
  have stays {v : Nat} (outside : v ∉ names pins) : a v = b v := by
    have none : ¬∃ l ∈ pins,l.1 = v := fun ⟨l,hl,same⟩ => outside (List.mem_map.mpr ⟨l,hl,same⟩)
    exact dite_eq_right none
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  apply (Clause.eval_eq_true_iff ..).mpr
  cases h : served pins r
  · have inResidual : visible pins r ∈ residual f pins :=
      List.mem_map_of_mem (pending_exact.mpr ⟨hr,h⟩)
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp solved _ inResidual)
    have ⟨old,off⟩ := visible_exact.mp hl
    exact ⟨l,old,(stays off).trans truth⟩
  · obtain ⟨l,inPins,onRow⟩ := (served_exact pins r).mp h
    exact ⟨l,onRow,pinTruth inPins⟩

theorem reserve_repeated {f : CNF Nat} {pick : RowIndex f → Literal Nat} (valid : Valid (system f) pick) :
    ∃ pins, verifies f pins = true ∧ pins.length = (repeated pick).card ∧
      pins ⊆ f.flatten ∧ ∀ v,v ∈ names pins ↔ v ∈ repeated pick := by
  classical
  obtain ⟨a,_,signs⟩ := selection_model valid
  let pins := (repeated pick).toList.map (fun v => (v,a v))
  have nameEq : names pins = (repeated pick).toList := by simp [names,pins,List.map_map,Function.comp_def]
  have screen (v : Nat) : v ∈ names pins ↔ v ∈ repeated pick := by rw [nameEq,Finset.mem_toList]
  have unique : (names pins).Nodup := by rw [nameEq]; exact Finset.nodup_toList _
  have size : pins.length = (repeated pick).card := by simp [pins]
  have covered (i : RowIndex f) (many : (pick i).1 ∈ repeated pick) : served pins f[i.val] = true := by
    have row : pick i ∈ f[i.val] := valid.1 i
    have atPin : pick i ∈ pins :=
      List.mem_map.mpr ⟨(pick i).1,Finset.mem_toList.mpr many,Prod.ext rfl (signs i)⟩
    exact (served_exact pins _).mpr ⟨pick i,atPin,row⟩
  obtain ⟨embed,indexed⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (l := f) (p := fun r => !served pins r))
  have sizeRow : (residual f pins).length = (pending f pins).length := List.length_map _
  let row (i : RowIndex (residual f pins)) : RowIndex f := embed (i.cast sizeRow)
  have inPending (i : RowIndex (residual f pins)) :
      (pending f pins).get (i.cast sizeRow) = f.get (row i) := indexed _
  have notServed (i : RowIndex (residual f pins)) : served pins f[(row i).val] = false := by
    have there : (pending f pins).get (i.cast sizeRow) ∈ pending f pins := List.get_mem _ _
    rw [inPending] at there
    exact (pending_exact.mp there).2
  have off (i : RowIndex (residual f pins)) : (pick (row i)).1 ∉ repeated pick := by
    intro many
    have yes := covered (row i) many
    rw [notServed i] at yes
    contradiction
  have matching : HasRepresentatives (residual f pins) := by
    refine ⟨fun i => (pick (row i)).1,?_,?_⟩
    · intro i j same
      by_contra apart
      have rowApart : row i ≠ row j := fun eq => apart (Fin.ext
        (congrArg (fun a : Fin (pending f pins).length => a.val) (embed.injective eq)))
      exact off i (repeated_iff_two.mpr ⟨row i,row j,rowApart,rfl,same.symm⟩)
    · intro i
      unfold residual
      rw [List.getElem_map]
      change (pick (row i)).1 ∈ (visible pins ((pending f pins).get (i.cast sizeRow))).map Prod.fst
      rw [inPending i]
      exact List.mem_map_of_mem (visible_exact.mpr ⟨valid.1 (row i),fun h => off i ((screen _).mp h)⟩)
  have drawn : pins ⊆ f.flatten := by
    intro l usedPin
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp usedPin
    obtain ⟨i,iv⟩ := (ChoiceCapacity.mem_used (system f)).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
    have same : pick i = (v,a v) := Prod.ext iv ((signs i).symm.trans (congrArg a iv))
    exact List.mem_flatten.mpr ⟨f[i.val],List.getElem_mem i.isLt,same ▸ valid.1 i⟩
  exact ⟨pins,(verifies_iff ..).mpr ⟨unique,matching⟩,size,drawn,screen⟩

theorem exact_at_maximum_deficit {f : CNF Nat} {m : Matching (system f)} (largest : Largest m) :
    f.Satisfiable ↔ ∃ pins, pins.length ≤ f.length - m.colors.card ∧ pins ⊆ f.flatten ∧
      verifies f pins = true := by
  constructor
  · intro sat
    obtain ⟨pick,valid,_,reuseEq⟩ := optimal_reuse largest sat
    obtain ⟨pins,accepted,size,drawn,_⟩ := reserve_repeated valid
    exact ⟨pins,by rw [size,← reuseEq]; exact repeated_size pick,drawn,accepted⟩
  · rintro ⟨pins,_,_,accepted⟩
    exact verifies_sound accepted

def unused (l : Literal Nat) (alphabet : Pins) : Pins := alphabet.filter (fun m => m.1 != l.1)

def plans : Nat → Pins → List Pins
  | 0, _ => [[]]
  | k+1, alphabet => [] :: alphabet.flatMap (fun l => (plans k (unused l alphabet)).map (l :: ·))

theorem plans_complete {k : Nat} {alphabet pins : Pins} (inside : pins ⊆ alphabet)
    (unique : (names pins).Nodup) (size : pins.length ≤ k) : pins ∈ plans k alphabet := by
  induction k generalizing alphabet pins with
  | zero =>
    have empty : pins = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp size)
    simp [empty,plans]
  | succ k ih =>
    cases pins with
    | nil => exact List.mem_cons_self
    | cons l rest =>
      have ⟨avoid,tail⟩ := List.nodup_cons.mp unique
      have subset : rest ⊆ unused l alphabet := by
        intro m hm
        have apart : m.1 ≠ l.1 := fun eq => avoid (List.mem_map.mpr ⟨m,hm,eq⟩)
        exact List.mem_filter.mpr ⟨inside (List.mem_cons_of_mem _ hm),by simp [apart]⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,inside List.mem_cons_self,
        List.mem_map_of_mem (ih subset tail (Nat.le_of_succ_le_succ size))⟩)

private theorem flatMap_bound {A B : Type} (xs : List A) (F : A → List B) (n : Nat)
    (size : ∀ x ∈ xs,(F x).length ≤ n) : (xs.flatMap F).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (size x List.mem_cons_self) (ih (fun y hy => size y (List.mem_cons_of_mem _ hy))) |>.trans_eq
      (Nat.add_comm _ _)

theorem plans_count (k : Nat) (alphabet : Pins) : (plans k alphabet).length ≤ (alphabet.length+1)^k := by
  induction k generalizing alphabet with
  | zero => exact le_rfl
  | succ k ih =>
    have emitted : (alphabet.flatMap (fun l => (plans k (unused l alphabet)).map (l :: ·))).length ≤
        alphabet.length*(alphabet.length+1)^k := by
      apply flatMap_bound
      intro l _
      rw [List.length_map]
      exact (ih (unused l alphabet)).trans (Nat.pow_le_pow_left (by unfold unused; have h := List.length_filter_le (l := alphabet) (fun m => m.1 != l.1); omega) k)
    have positive : 0 < (alphabet.length+1)^k := Nat.pow_pos (by omega)
    simp only [plans,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm ((alphabet.length+1)^k) alphabet.length]
    omega

def solveWithin (k : Nat) (f : CNF Nat) : Bool :=
  (plans k f.flatten.dedup).any (verifies f)

theorem solveWithin_sound {f : CNF Nat} {k : Nat} (yes : solveWithin k f = true) : f.Satisfiable := by
  obtain ⟨pins,_,accepted⟩ := List.any_eq_true.mp yes
  exact verifies_sound accepted

theorem solveWithin_exact {f : CNF Nat} {m : Matching (system f)} (largest : Largest m)
    {k : Nat} (enough : f.length - m.colors.card ≤ k) :
    solveWithin k f = true ↔ f.Satisfiable := by
  refine ⟨solveWithin_sound,?_⟩
  intro sat
  obtain ⟨pins,size,drawn,accepted⟩ := (exact_at_maximum_deficit largest).mp sat
  exact List.any_eq_true.mpr ⟨pins,plans_complete (fun _ h => List.mem_dedup.mpr (drawn h))
    ((verifies_iff ..).mp accepted).1 (size.trans enough),accepted⟩

end CanonicalResidual.SignedChoice
