import AffineConditionalSyndromeBasisComponents
import ResidualSemanticSupportChoiceMatchingLayout

namespace BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching

open Cslib Cslib.BitString CanonicalResidual.SemanticSupport
open scoped BigOperators

set_option maxHeartbeats 1900000

def active (w : Bits) : List Nat :=
  (List.range w.length).filter (fun j => w.getD j false)

private theorem active_mem {w : Bits} {j : Nat} :
    j ∈ active w ↔ w.getD j false = true := by
  simp only [active,List.mem_filter,List.mem_range]
  refine ⟨And.right,fun on => ⟨?_,on⟩⟩
  by_contra! late
  rw [List.getD_eq_default _ _ late] at on
  contradiction

def singletonSupport (w : Bits) : Bool := decide ((active w).length ≤ 1)

def Lone (w : Bits) : Prop :=
  ∀ i j, w.getD i false = true → w.getD j false = true → i = j

theorem singletonSupport_exact (w : Bits) : singletonSupport w = true ↔ Lone w := by
  rw [singletonSupport,decide_eq_true_eq]
  simp only [Lone,← active_mem]
  have nd : (active w).Nodup := (List.nodup_range).filter _
  generalize h : active w = js at nd ⊢
  cases js with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil => simp
    | cons y ys =>
      have apart : x ≠ y := fun same => (List.nodup_cons.mp nd).1 (same ▸ List.mem_cons_self)
      constructor
      · simp
      · intro no
        exact (apart (no x y List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))).elim

def Shape (q : Instance) : Prop :=
  (∀ row ∈ q.2, zeroWord q.1 ∈ row) ∧ (∀ w ∈ q.2.flatten, Lone w)

def check (q : Instance) : Bool :=
  (q.2.all (fun row => row.contains (zeroWord q.1))) && q.2.flatten.all singletonSupport

theorem check_exact (q : Instance) : check q = true ↔ Shape q := by
  simp only [check,Shape,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,singletonSupport_exact]

def real (i : Nat) : ChoiceMatching.Choice := (0,i,false)
def dummy (j : Nat) : ChoiceMatching.Choice := (1,j,false)

def menu (q : Instance) (j : Nat) : List ChoiceMatching.Choice :=
  if q.1.getD j false then
    ((List.range q.2.length).filter (fun i => (q.2.getD i []).any (fun w => w.getD j false))).map real
  else [dummy j]

def menus (q : Instance) : ChoiceMatching.Lists :=
  (List.range q.1.length).map (menu q)

abbrev Demand (q : Instance) := {j : Fin q.1.length // q.1.getD j.val false = true}

def HasOwners (q : Instance) : Prop :=
  ∃ owner : Demand q → Fin q.2.length, Function.Injective owner ∧
    ∀ j, ∃ w ∈ q.2[(owner j).val], w.getD j.val.val false = true

private theorem menu_real {q : Instance} {j : Nat} (on : q.1.getD j false = true)
    {c : ChoiceMatching.Choice} :
    c ∈ menu q j ↔ ∃ i : Fin q.2.length, c = real i.val ∧
      ∃ w ∈ q.2[i.val], w.getD j false = true := by
  rw [menu,ite_eq_left on]
  simp only [List.mem_map,List.mem_filter,List.mem_range,List.any_eq_true]
  constructor
  · rintro ⟨i,⟨hi,w,hw,bit⟩,rfl⟩
    exact ⟨⟨i,hi⟩,rfl,w,by rwa [List.getD_eq_getElem _ _ hi] at hw,bit⟩
  · rintro ⟨i,rfl,w,hw,bit⟩
    exact ⟨i.val,⟨i.isLt,w,by rwa [List.getD_eq_getElem _ _ i.isLt],bit⟩,rfl⟩

theorem menus_exact (q : Instance) : ChoiceMatching.Matchable (menus q) ↔ HasOwners q := by
  classical
  let size : (menus q).length = q.1.length := by simp [menus]
  let place (j : Fin q.1.length) : Fin (menus q).length := j.cast size.symm
  have atMenu (j : Fin q.1.length) : (menus q)[(place j).val] = menu q j.val := by
    simp only [menus,List.getElem_map,List.getElem_range]
    rfl
  constructor
  · rintro ⟨pick,unique,valid⟩
    have existsOwner (j : Demand q) :
        ∃ i : Fin q.2.length, pick (place j.val) = real i.val ∧
          ∃ w ∈ q.2[i.val], w.getD j.val.val false = true := by
      apply (menu_real j.property).mp
      rw [← atMenu j.val]
      exact valid (place j.val)
    choose owner fromMenu offered using existsOwner
    refine ⟨owner,?_,offered⟩
    intro a b eq
    have same : pick (place a.val) = pick (place b.val) :=
      (fromMenu a).trans (eq ▸ (fromMenu b).symm)
    exact Subtype.ext (Fin.ext (congrArg (fun i : Fin (menus q).length => i.val) (unique same)))
  · rintro ⟨owner,unique,offered⟩
    let pick (j : Fin q.1.length) : ChoiceMatching.Choice :=
      if h : q.1.getD j.val false = true then real (owner ⟨j,h⟩).val else dummy j.val
    have injective : Function.Injective pick := by
      intro a b same
      unfold pick at same
      split at same <;> split at same
      · have sameOwner : owner ⟨a,_⟩ = owner ⟨b,_⟩ :=
          Fin.ext (congrArg (fun c : ChoiceMatching.Choice => c.2.1) same)
        exact congrArg Subtype.val (unique sameOwner)
      · cases same
      · cases same
      · exact Fin.ext (congrArg (fun c : ChoiceMatching.Choice => c.2.1) same)
    refine ⟨fun i => pick (i.cast size),
      fun a b same => Fin.ext (congrArg (fun i : Fin q.1.length => i.val) (injective same)),?_⟩
    intro i
    let j := i.cast size
    have found : (menus q)[i.val] = menu q j.val := atMenu j
    rw [found]
    change pick j ∈ menu q j.val
    dsimp only [pick]
    by_cases live : q.1.getD j.val false = true
    · rw [dite_eq_left live]
      exact (menu_real live).mpr ⟨_,rfl,offered ⟨j,live⟩⟩
    · rw [dite_eq_right live,menu,ite_eq_right live]
      exact List.mem_cons_self

private theorem choices_indexed (m : Nat) (bs : Blocks) (z : Word m) :
    z ∈ choices m bs ↔ ∃ u : Fin bs.length → Bits, (∀ i, u i ∈ bs[i.val]) ∧
      (∑ i, ofList m (u i)) = z := by
  induction bs generalizing z with
  | nil =>
    change z = 0 ↔ ∃ u : Fin 0 → Bits, (∀ i, u i ∈ ([] : Blocks)[i.val]) ∧ (∑ i, ofList m (u i)) = z
    simp [eq_comm]
  | cons row rest ih =>
    constructor
    · rintro ⟨x,hx,y,hy,eq⟩
      obtain ⟨u,used,sum⟩ := (ih y).mp hy
      refine ⟨Fin.cons x u,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hx
        · simpa using used j
      · change (∑ i : Fin (rest.length+1), ofList m ((Fin.cons x u : Fin (rest.length+1) → Bits) i)) = z
        rw [Fin.sum_univ_succ,Fin.cons_zero]
        simp only [Fin.cons_succ,sum,eq]
    · rintro ⟨u,used,sum⟩
      let tail := fun i : Fin rest.length => u i.succ
      refine ⟨u 0,used 0,∑ i, ofList m (tail i),(ih _).mpr ⟨tail,fun i => used i.succ,rfl⟩,?_⟩
      exact (Fin.sum_univ_succ (fun i : Fin (rest.length+1) => ofList m (u i))).symm.trans sum

/-- Every live parity coordinate needs one owner. All extra uses can be returned to zero. -/
theorem owners_exact {q : Instance} (shape : Shape q) : HasOwners q ↔ RePair.HasSum q := by
  classical
  let S := Fin q.2.length
  let P := Fin q.1.length
  unfold RePair.HasSum
  rw [choices_indexed]
  constructor
  · rintro ⟨owner,unique,offered⟩
    choose w listed active using offered
    let use (i : S) : Bits := if h : ∃ j, owner j = i then w (Classical.choose h) else zeroWord q.1
    have allowed (i : S) : use i ∈ q.2[i.val] := by
      unfold use
      split
      · rename_i found
        let d := Classical.choose found
        exact (congrArg (fun u : S => w d ∈ q.2[u.val]) (Classical.choose_spec found)).mp (listed d)
      · exact shape.1 _ (List.getElem_mem i.isLt)
    have select (j : Demand q) : use (owner j) = w j := by
      dsimp only [use]
      have found : ∃ k, owner k = owner j := ⟨j,rfl⟩
      rw [dite_eq_left found]
      exact congrArg w (unique (Classical.choose_spec found))
    have hit (i : S) (j : P) :
        ofList q.1.length (use i) j = true ↔ ∃ d : Demand q, d.val = j ∧ owner d = i := by
      unfold use
      split
      · rename_i found
        let d := Classical.choose found
        have hd : owner d = i := Classical.choose_spec found
        constructor
        · intro on
          have only := shape.2 _ (List.mem_flatten.mpr ⟨_,List.getElem_mem (owner d).isLt,listed d⟩)
          exact ⟨d,Fin.ext (only _ _ (active d) on),hd⟩
        · rintro ⟨other,rfl,hi⟩
          have same : other = d := unique (hi.trans hd.symm)
          change ofList q.1.length (w d) other.val = true
          rw [same]
          exact active d
      · rename_i absent
        rw [read_zero,Pi.zero_apply,Bool.zero_eq_false]
        exact iff_of_false Bool.false_ne_true (fun ⟨d,_,hd⟩ => absent ⟨d,hd⟩)
    refine ⟨use,allowed,?_⟩
    funext j
    rw [Finset.sum_apply]
    by_cases h : q.1.getD j.val false = true
    · let d : Demand q := ⟨j,h⟩
      rw [Finset.sum_eq_single (owner d)]
      · change ofList q.1.length (use (owner d)) j = q.1.getD j.val false
        rw [h,select d]
        exact active d
      · intro i _ neq
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨other,here,eq⟩ := (hit i j).mp on
        have same : other = d := Subtype.ext here
        exact neq (same ▸ eq).symm
      · simp
    · have off (i : S) : ofList q.1.length (use i) j = 0 := by
        rw [Bool.zero_eq_false]
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨other,here,_⟩ := (hit i j).mp on
        exact h (here ▸ other.property)
      rw [Finset.sum_eq_zero (fun i _ => off i)]
      exact (Bool.eq_false_iff.mpr h).symm
  · rintro ⟨pick,used,total⟩
    have occurs (j : Demand q) : ∃ i : S, (ofList q.1.length (pick i)) j.val = true := by
      by_contra! absent
      have line := congrFun total j.val
      rw [Finset.sum_apply] at line
      have zero : ∀ i : S, (ofList q.1.length (pick i)) j.val = 0 := fun i =>
        Bool.zero_eq_false.symm ▸ Bool.eq_false_iff.mpr (absent i)
      rw [Finset.sum_eq_zero (fun i _ => zero i)] at line
      exact Bool.false_ne_true (Bool.zero_eq_false.symm.trans (line.trans j.property))
    choose owner live using occurs
    refine ⟨owner,?_,fun j => ⟨pick (owner j),used _,live j⟩⟩
    intro a b eq
    have lone := shape.2 _ (List.mem_flatten.mpr ⟨_,List.getElem_mem (owner a).isLt,used (owner a)⟩)
    exact Subtype.ext (Fin.ext (lone _ _ (live a) (eq ▸ live b)))

def attempt (q : Instance) : Option Bool :=
  if check q then some (ChoiceMatching.decideMatch (menus q)) else none

theorem attempt_sound {q : Instance} {b : Bool} (out : attempt q = some b) :
    b = true ↔ RePair.HasSum q := by
  unfold attempt at out
  split at out
  · rename_i admitted
    cases out
    exact (ChoiceMatching.decideMatch_exact _).trans
      ((menus_exact q).trans (owners_exact ((check_exact q).mp admitted)))
  · contradiction

theorem attempt_complete {q : Instance} (shape : Shape q) :
    ∃ b, attempt q = some b := by
  exact ⟨ChoiceMatching.decideMatch (menus q),by simp [attempt,(check_exact q).mpr shape]⟩

def attemptInBasis (q : Instance) : Option Bool :=
  let norm := BasisComponents.normalize q
  let bs := BasisComponents.basis norm
  if inSpan bs norm.1 then attempt (BasisComponents.transform norm bs) else some false

theorem attemptInBasis_sound {q : Instance} {v : Bool} (out : attemptInBasis q = some v) :
    v = true ↔ RePair.HasSum q := by
  let norm := BasisComponents.normalize q
  let bs := BasisComponents.basis norm
  have wide := BasisComponents.normalize_width q
  change (if inSpan bs norm.1 then attempt (BasisComponents.transform norm bs)
    else some false) = some v at out
  cases tested : inSpan bs norm.1 with
  | true =>
    exact (attempt_sound (by simpa only [tested,ite_true] using out)).trans
      ((BasisComponents.transform_exact norm wide tested).trans (BasisComponents.normalize_exact q).symm)
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [tested,Bool.false_eq_true,ite_false] using out)
    have no := BasisComponents.outside_basis wide tested
    simp [← eq,BasisComponents.normalize_exact q,no]

theorem attemptInBasis_complete (q : Instance)
    (shape : Shape (BasisComponents.transform (BasisComponents.normalize q)
      (BasisComponents.basis (BasisComponents.normalize q)))) :
    ∃ v, attemptInBasis q = some v := by
  obtain ⟨v,success⟩ := attempt_complete shape
  unfold attemptInBasis
  dsimp only
  split
  · exact ⟨v,success⟩
  · exact ⟨false,rfl⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching
