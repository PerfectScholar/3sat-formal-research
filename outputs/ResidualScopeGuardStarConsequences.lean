import ResidualScopeGuardStarSelectionNative
import ResidualJointPhaseHullNative

/-! Share the binary consequences of every incident star, including inexact projections. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

open Cslib.Logic.PL Cslib.Complexity

abbrev Star := Nat × CNF Nat
abbrev Panels := Nat × List (CNF Nat)
abbrev Setup := CNF Nat × (List Star × CNF Nat)

def catalog (f : CNF Nat) : CNF Nat := (BinaryCoreSummary.catalog f.distinctVars).dedup

def setup (f : CNF Nat) : Setup :=
  (Discovered.base f,f.distinctVars.map (fun v => (v,Discovered.star f v)),catalog f)

def branch (b : CNF Nat) (s : Star) (bit : Bool) : CNF Nat :=
  b ++ CommonPivot.branch s.2 s.1 bit

def panel (b : CNF Nat) (s : Star) : Panels := (s.1,[branch b s false,branch b s true])

def panels (p : Setup) (learned : CNF Nat) : List Panels :=
  p.2.1.map (panel (p.1 ++ learned))

def accepts (p : Panels) (r : Clause Nat) : Bool :=
  !(CommonPivot.touches p.1 r) && JointPhaseHull.common p.2 r

def keep (reports : List Panels) (learned : CNF Nat) (r : Clause Nat) : Bool :=
  learned.contains r || reports.any (fun p => accepts p r)

def grow (p : Setup) (learned : CNF Nat) : CNF Nat :=
  let reports := panels p learned
  p.2.2.filter (keep reports learned)

def rounds (p : Setup) (k : Nat) : CNF Nat := (grow p)^[k] []

def closure (f : CNF Nat) : CNF Nat := rounds (setup f) (catalog f).length

theorem catalog_mem (f : CNF Nat) (r : Clause Nat) :
    r ∈ catalog f ↔ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ f.distinctVars := by
  simp only [catalog,List.mem_dedup,BinaryCoreSummary.catalog_spec]

theorem grow_sublist (p : Setup) (l : CNF Nat) : (grow p l).Sublist p.2.2 := List.filter_sublist

theorem rounds_sublist (p : Setup) (k : Nat) : (rounds p k).Sublist p.2.2 := by
  cases k with
  | zero => exact List.nil_sublist _
  | succ k =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact grow_sublist _ _

theorem retain {p : Setup} {l : CNF Nat} (inside : l ⊆ p.2.2) : l ⊆ grow p l := by
  intro r used
  exact List.mem_filter.mpr ⟨inside used,by simp [keep,used]⟩

theorem rounds_increasing (p : Setup) {i j : Nat} (order : i ≤ j) : rounds p i ⊆ rounds p j := by
  induction order with
  | refl => exact List.Subset.refl _
  | @step j _ ih =>
    intro r used
    have keeps := retain (p := p) (rounds_sublist p j).subset (ih used)
    simpa only [rounds,Function.iterate_succ_apply'] using keeps

private theorem beta_branch (b : CNF Nat) (s : Star) (bit : Bool) (a : Nat → Bool) :
    (branch b s bit).eval a = true ↔ b.eval a = true ∧ a s.1 = bit ∧ s.2.eval a = true := by
  rw [branch,CNF.eval_append,Bool.and_eq_true,CommonPivot.branch_eval]

private theorem star_width {f : CNF Nat} {v : Nat} (small : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ Discovered.star f v, r.length ≤ 3 := fun r h =>
  small r (List.mem_filter.mp (List.mem_filter.mp h).1).1

private theorem star_common (f : CNF Nat) (v : Nat) :
    CommonPivot.common (Discovered.star f v) v = true := by
  apply (CommonPivot.common_iff ..).mpr
  intro r hr
  exact (CommonPivot.touches_iff ..).mp (List.mem_filter.mp hr).2

theorem grow_mem {f l : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (within : l ⊆ catalog f) (r : Clause Nat) :
    r ∈ grow (setup f) l ↔ r ∈ catalog f ∧
      (r ∈ l ∨ ∃ v ∈ f.distinctVars, CommonPivot.touches v r = false ∧ ∀ a,
        (Discovered.base f ++ l : CNF Nat).eval a = true →
        (Discovered.star f v).eval a = true → r.eval a = true) := by
  have core : LocalBinary.Binary (Discovered.base f ++ l) :=
    fun c hc => (List.mem_append.mp hc).elim (LocalBinary.start_binary f c)
      (fun used => ((catalog_mem f c).mp (within used)).1)
  have localTest (v : Nat) :
      accepts (panel (Discovered.base f ++ l) (v,Discovered.star f v)) r = true ↔
        CommonPivot.touches v r = false ∧ ∀ a,
          (Discovered.base f ++ l : CNF Nat).eval a = true →
          (Discovered.star f v).eval a = true → r.eval a = true := by
    let b : CNF Nat := Discovered.base f ++ l
    let s : Star := (v,Discovered.star f v)
    have narrow (bit : Bool) : LocalBinary.Binary (branch b s bit) := by
      intro c hc
      exact (List.mem_append.mp hc).elim (core c)
        (CommonPivot.branch_binary (star_common f v) (star_width small) bit c)
    have both : ∀ g ∈ [branch b s false,branch b s true], LocalBinary.Binary g := by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl
      · exact narrow false
      · exact narrow true
    change (!(CommonPivot.touches v r) && JointPhaseHull.common [branch b s false,branch b s true] r) = true ↔ _
    simp only [Bool.and_eq_true,Bool.not_eq_true',JointPhaseHull.common_spec both]
    apply and_congr_right
    intro _
    constructor
    · intro tests a inBase inStar
      cases on : a v
      · exact tests _ (by simp) a ((beta_branch b s false a).mpr ⟨inBase,on,inStar⟩)
      · exact tests _ (by simp) a ((beta_branch b s true a).mpr ⟨inBase,on,inStar⟩)
    · intro yes g used a model
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · have test := (beta_branch b s false a).mp model
        exact yes a test.1 test.2.2
      · have test := (beta_branch b s true a).mp model
        exact yes a test.1 test.2.2
  simp only [grow,keep,setup,panels,List.map_map,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true,List.mem_map]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,⟨v,listed,rfl⟩,test⟩
    exact ⟨v,listed,(localTest v).mp test⟩
  · rintro ⟨v,listed,test⟩
    exact ⟨_,⟨v,listed,rfl⟩,(localTest v).mpr test⟩

private theorem model_subset {f g : CNF Nat} (part : g ⊆ f) {a : Nat → Bool}
    (model : f.eval a = true) : g.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (part used))

theorem grow_monotone {f l m : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (left : l ⊆ catalog f) (right : m ⊆ catalog f) (between : l ⊆ m) :
    grow (setup f) l ⊆ grow (setup f) m := by
  intro r hr
  obtain ⟨used,prior | ⟨v,present,omits,entails⟩⟩ := (grow_mem small left r).mp hr
  · exact (grow_mem small right r).mpr ⟨used,Or.inl (between prior)⟩
  · refine (grow_mem small right r).mpr ⟨used,Or.inr ⟨v,present,omits,?_⟩⟩
    intro a sat star
    have part : (Discovered.base f ++ l : CNF Nat) ⊆ Discovered.base f ++ m := by
      intro c hc
      exact (List.mem_append.mp hc).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (between h))
    exact entails a (model_subset part sat) star

theorem rounds_model {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool)
    (model : f.eval a = true) (k : Nat) : (rounds (setup f) k).eval a = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hyp := (rounds_sublist (setup f) k).subset
    unfold rounds at *
    rw [Function.iterate_succ_apply']
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨_,old | ⟨v,_,_,entails⟩⟩ := (grow_mem small hyp r).mp used
    · exact (CNF.eval_eq_true_iff ..).mp ih r old
    · have baseGood : (Discovered.base f).eval a = true :=
        model_subset (fun _ h => (List.mem_filter.mp h).1) model
      have starGood : (Discovered.star f v).eval a = true :=
        model_subset (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1) model
      exact entails a (by simp only [CNF.eval_append,Bool.and_eq_true,baseGood,ih,and_self]) starGood

private def Canonical (p : Setup) (l : CNF Nat) : Prop :=
  ∃ test : Clause Nat → Bool, l = p.2.2.filter test

private theorem grow_is_canonical (p : Setup) (l : CNF Nat) : Canonical p (grow p l) :=
  ⟨keep (panels p l) l,rfl⟩

private theorem canonical_grows {p : Setup} {l : CNF Nat} (canonical : Canonical p l) :
    l.Sublist (grow p l) := by
  obtain ⟨test,eq⟩ := canonical
  have retrim : (grow p l).filter test = l := by
    unfold grow
    conv_rhs => rw [eq]
    rw [List.filter_filter]
    apply List.filter_congr
    intro r used
    cases flag : test r
    · simp
    · have inside : r ∈ l := eq.symm ▸ List.mem_filter.mpr ⟨used,flag⟩
      have present : l.contains r = true := List.contains_iff_mem.mpr inside
      simp only [keep,present,Bool.true_or,Bool.true_and]
  have sub : ((grow p l).filter test).Sublist (grow p l) := List.filter_sublist
  rw [retrim] at sub
  exact sub

private theorem fixed_after (p : Setup) (k : Nat) (l : CNF Nat) (canon : Canonical p l)
    (budget : p.2.2.length ≤ k + l.length) : grow p ((grow p)^[k] l) = (grow p)^[k] l := by
  induction k generalizing l with
  | zero =>
    change grow p l = l
    have up := canonical_grows canon
    have cap := (grow_sublist p l).length_le
    have lower := up.length_le
    exact (up.eq_of_length (by omega)).symm
  | succ k ih =>
    by_cases eq : grow p l = l
    · rw [Function.iterate_fixed eq,eq]
    · have step : l.length < (grow p l).length := by
        apply lt_of_le_of_ne (canonical_grows canon).length_le
        exact fun len => eq ((canonical_grows canon).eq_of_length len).symm
      rw [Function.iterate_succ_apply]
      exact ih (grow p l) (grow_is_canonical p l) (by omega)

theorem closure_fixed (f : CNF Nat) : grow (setup f) (closure f) = closure f := by
  exact fixed_after (setup f) (catalog f).length [] ⟨fun _ => false,by simp⟩ (by simp [setup])

theorem closure_least {f m : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (inside : m ⊆ catalog f) (fixed : grow (setup f) m = m) : closure f ⊆ m := by
  have inv (k : Nat) : rounds (setup f) k ⊆ m := by
    induction k with
    | zero => exact fun _ missing => (List.not_mem_nil missing).elim
    | succ k ih =>
      have grows := grow_monotone small (rounds_sublist (setup f) k).subset inside ih
      unfold rounds at *
      rw [Function.iterate_succ_apply',← fixed]
      exact grows
  exact inv _

def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

def finish (f l : CNF Nat) : Option Bool :=
  if TwoSAT.solve (Discovered.base f ++ l) then LocalBinary.tryBinary (f ++ l) else some false

def solve (f : CNF Nat) : Option Bool := if widthCheck f then finish f (closure f) else none

theorem finish_exact {f l : CNF Nat} (binary : LocalBinary.Binary l)
    (entails : ∀ a : Nat → Bool, f.eval a = true → l.eval a = true)
    {answer : Bool} (got : finish f l = some answer) : answer = true ↔ f.Satisfiable := by
  cases test : TwoSAT.solve (Discovered.base f ++ l) with
  | false =>
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      have width : LocalBinary.Binary (Discovered.base f ++ l) :=
        fun r hr => (List.mem_append.mp hr).elim (LocalBinary.start_binary f r) (binary r)
      have small := model_subset (g := Discovered.base f) (fun _ used => (List.mem_filter.mp used).1) model
      have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨width,⟨a,by
        simp [CNF.eval_append,small,entails a model]⟩⟩
      simp [test] at yes
    simp only [finish,test,Bool.false_eq_true,ite_false,Option.some.injEq] at got
    simp [← got,no]
  | true =>
    have verdict : LocalBinary.tryBinary (f ++ l) = some answer := by simpa [finish,test] using got
    refine (LocalBinary.binary_answer_correct _ _ verdict).trans ?_
    apply exists_congr
    intro a
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨fun h => h.1,fun h => ⟨h,entails a h⟩⟩

theorem solve_exact {f : CNF Nat} {answer : Bool} (got : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases width : widthCheck f with
  | false => simp [solve,width] at got
  | true =>
    have small : ∀ r ∈ f, r.length ≤ 3 := fun r h => of_decide_eq_true (List.all_eq_true.mp width r h)
    have binary : LocalBinary.Binary (closure f) := fun r hr =>
      ((catalog_mem f r).mp ((rounds_sublist (setup f) (catalog f).length).subset hr)).1
    exact finish_exact binary (fun a model => rounds_model small a model _)
      (by simpa [solve,width] using got)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
