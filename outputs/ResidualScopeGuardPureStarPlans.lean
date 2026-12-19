import ResidualScopeGuardStarSelectionNative

/-! Positive pending clauses make each unprotected incident pivot locally eliminable. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open Discovered (base pending star eligible)

def positive (f : CNF Nat) : Prop := ∀ r ∈ pending f, ∀ l ∈ r, l.2 = true

def width (f : CNF Nat) : Prop := ∀ r ∈ f, r.length ≤ 3

def visibleNames (f : CNF Nat) (r : Clause Nat) : List Nat :=
  (r.map Prod.fst).filter (fun v => !(base f).distinctVars.contains v)

theorem visible_mem {f : CNF Nat} {r : Clause Nat} {v : Nat} :
    v ∈ visibleNames f r ↔ CommonPivot.touches v r = true ∧ v ∉ (base f).vars := by
  simp only [visibleNames,List.mem_filter,List.mem_map,CommonPivot.touches_iff]
  have absent : (!(base f).distinctVars.contains v) = true ↔ v ∉ (base f).vars := by
    simp [CNF.mem_distinctVars]
  rw [absent]

theorem eligible_positive {f : CNF Nat} (small : width f) (pure : positive f)
    {v : Nat} (off : v ∉ (base f).vars) {row : Clause Nat} (seen : row ∈ star f v) :
    eligible f v = true := by
  let s := star f v
  let ns := Discovered.exterior f v
  have blocked : (base f).distinctVars.contains v = false := by simp [CNF.mem_distinctVars,off]
  have hasRow : (star f v).isEmpty = false := by
    apply Bool.eq_false_of_not_eq_true
    intro empty
    rw [List.isEmpty_iff.mp empty] at seen
    exact List.not_mem_nil seen
  have shape : BatchBinary.shape (LocalBinary.start s) = true := by
    apply (BatchBinary.shape_iff _).mpr
    refine ⟨LocalBinary.start_binary s,?_⟩
    intro r hr
    obtain ⟨picked,big⟩ := List.mem_filter.mp hr
    have top := small r (List.mem_filter.mp (List.mem_filter.mp picked).1).1
    have bottom : ¬ r.length ≤ 2 := by simpa [LocalBinary.isBinary] using big
    omega
  have common : CommonPivot.common (LocalBinary.start s).2 v = true := by
    apply (CommonPivot.common_iff ..).mpr
    intro r hr
    exact (CommonPivot.touches_iff ..).mp (List.mem_filter.mp (List.mem_filter.mp hr).1).2
  have exactView (a : Nat → Bool) : CNF.eval a ([] : CNF Nat) = true ↔ Projects s ns a := by
    refine ⟨fun _ => ⟨Function.update a v true,?_,?_⟩,fun _ => rfl⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨used,hit⟩ := List.mem_filter.mp hr
      obtain ⟨⟨w,b⟩,member,same⟩ := (CommonPivot.touches_iff ..).mp hit
      change w = v at same
      subst w
      have sgn : b = true := pure r used _ member
      subst b
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),member,by simp⟩
    · intro w hw
      exact Function.update_of_ne (bne_iff_ne.mp (List.mem_filter.mp hw).2) true a
  have ready := Distributed.projectOne_complete (q := (s,ns)) shape (Or.inr ⟨v,common⟩)
    (g := []) (fun _ h => (List.not_mem_nil h).elim) exactView
  change (Distributed.projectOne (star f v,Discovered.exterior f v)).isSome = true at ready
  simp only [eligible,blocked,hasRow,Bool.not_false,Bool.true_and,ready]

theorem pure_choices {f : CNF Nat} (small : width f) (pure : positive f) {r : Clause Nat}
    (used : r ∈ pending f) (v : Nat) :
    v ∈ choices (pivots f) r ↔ v ∈ visibleNames f r := by
  rw [choice_mem,visible_mem]
  constructor
  · rintro ⟨allowed,hit⟩
    have certified := (List.mem_filter.mp allowed).2
    simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at certified
    refine ⟨hit,?_⟩
    intro exists_
    have on : (base f).distinctVars.contains v = true :=
      List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr exists_)
    have absent := certified.1
    rw [on] at absent
    contradiction
  · rintro ⟨hit,absent⟩
    obtain ⟨⟨w,b⟩,member,same⟩ := (CommonPivot.touches_iff ..).mp hit
    change w = v at same
    subst w
    have inF := (List.mem_filter.mp used).1
    have name := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inF,b,member⟩)
    exact ⟨List.mem_filter.mpr ⟨name,eligible_positive small pure absent (List.mem_filter.mpr ⟨used,hit⟩)⟩,hit⟩

theorem exactlyOne_congr {xs ys : List Nat} (same : ∀ v, v ∈ xs ↔ v ∈ ys) (a : Nat → Bool) :
    ExactlyOne xs a ↔ ExactlyOne ys a := by
  constructor
  · rintro ⟨v,used,on,unique⟩
    exact ⟨v,(same v).mp used,on,fun w hw => unique w ((same w).mpr hw)⟩
  · rintro ⟨v,used,on,unique⟩
    exact ⟨v,(same v).mpr used,on,fun w hw => unique w ((same w).mp hw)⟩

theorem valid_visible {f : CNF Nat} (small : width f) (pure : positive f) (a : Nat → Bool) :
    Valid f a ↔ ∀ r ∈ pending f, ExactlyOne (visibleNames f r) a := by
  exact ⟨fun h r used => (exactlyOne_congr (pure_choices small pure used) a).mp (h r used),
    fun h r used => (exactlyOne_congr (pure_choices small pure used) a).mpr (h r used)⟩

def Promise (f : CNF Nat) : Prop := width f ∧ positive f ∧ f.eval (fun _ => true) = true

def PlanLanguage : Set (CNF Nat) := {f | Promise f ∧ ∃ a, Valid f a}

theorem promised_sat {f : CNF Nat} (h : Promise f) : f.Satisfiable := ⟨fun _ => true,h.2.2⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans
