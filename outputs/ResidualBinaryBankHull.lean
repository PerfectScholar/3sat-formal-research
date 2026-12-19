import ResidualPairProjectionSupportNative
import BinaryCoreBarrier

/-! Exact width-two representation of a disjunction of at most four binary CNFs. -/
namespace CanonicalResidual.BinaryBankHull

open Cslib.Logic.PL
open BoundaryStates (Fits PairTests MajorityClosed)
open PairProjectionSupport (alphabet mem_alphabet lists mem_lists)

abbrev Banks := List (CNF Nat)

def Models (fs : Banks) (a : Nat → Bool) : Prop := ∃ f ∈ fs, f.eval a = true

def names (fs : Banks) : List Nat := CNF.distinctVars fs.flatten

def catalogue (fs : Banks) : CNF Nat := lists 2 (alphabet (names fs))

theorem mem_catalogue {fs : Banks} {r : Clause Nat} :
    r ∈ catalogue fs ↔ r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ names fs := by
  simp [catalogue,mem_lists,List.subset_def,mem_alphabet]

theorem agrees_on_names {fs : Banks} {a b : Nat → Bool}
    (same : ∀ v ∈ names fs,a v = b v) : Models fs a ↔ Models fs b := by
  have agreeBank (f : CNF Nat) (used : f ∈ fs) : f.eval a = f.eval b := by
    apply CNF.eval_congr
    intro v live
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp live
    exact same v (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,List.mem_flatten.mpr ⟨f,used,hr⟩,s,hl⟩))
  exact exists_congr fun f => and_congr_right fun used => by rw [agreeBank f used]

def entails (fs : Banks) (r : Clause Nat) : Bool := fs.all fun f => JointPivot.implies (f,[r])

theorem entails_iff {fs : Banks} (width : ∀ f ∈ fs, ∀ r ∈ f,r.length ≤ 2) (r : Clause Nat) :
    entails fs r = true ↔ ∀ a : Nat → Bool, Models fs a → r.eval a = true := by
  simp only [entails,List.all_eq_true]
  constructor
  · rintro h a ⟨f,used,yes⟩
    have single := (JointPivot.implies_spec f [r] (width f used)).mp (h f used) a yes
    exact (CNF.eval_eq_true_iff ..).mp single r (by simp)
  · intro h f used
    apply (JointPivot.implies_spec f [r] (width f used)).mpr
    intro a yes
    simpa [CNF.eval_cons,CNF.eval_nil] using h a ⟨f,used,yes⟩

def hull (fs : Banks) : CNF Nat := (catalogue fs).filter (entails fs)

theorem hull_width (fs : Banks) : ∀ r ∈ hull fs,r.length ≤ 2 :=
  fun _ h => (mem_catalogue.mp (List.mem_filter.mp h).1).1

theorem hull_forward {fs : Banks} (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) {a : Nat → Bool}
    (model : Models fs a) : (hull fs).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  exact (entails_iff width r).mp (List.mem_filter.mp used).2 a model

private theorem negated_fails (q : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (q.map Std.Sat.Literal.negate) = false ↔ Fits a q := by
  simp only [Clause.eval_eq_false_iff,Fits,List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  change a l.1 = !(!l.2) ↔ a l.1 = l.2
  rw [Bool.not_not]

theorem hull_reverse_of_majority {fs : Banks} (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2)
    (closed : MajorityClosed (Models fs)) {a : Nat → Bool} (model : (hull fs).eval a = true) :
    Models fs a := by
  let pins := (names fs).map fun v => (v,a v)
  have pin_info {l : Literal Nat} (used : l ∈ pins) : l.1 ∈ names fs ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have tests : PairTests (Models fs) pins := by
    intro q small sub
    by_contra absent
    let bad : Clause Nat := q.map Std.Sat.Literal.negate
    have belongs : bad ∈ catalogue fs := mem_catalogue.mpr ⟨by simpa [bad] using small,fun l hl => by
      obtain ⟨old,here,rfl⟩ := List.mem_map.mp hl
      exact (pin_info (sub old here)).1⟩
    have entailed : entails fs bad = true := (entails_iff width bad).mpr fun b hb => by
      cases hit : bad.eval b
      · exact (absent ⟨b,hb,(negated_fails q b).mp hit⟩).elim
      · rfl
    have has : bad ∈ hull fs := List.mem_filter.mpr ⟨belongs,entailed⟩
    have falseRow := (negated_fails q a).mpr fun l hl => (pin_info (sub l hl)).2
    exact Bool.false_ne_true (falseRow.symm.trans ((CNF.eval_eq_true_iff ..).mp model bad has))
  obtain ⟨b,yes,matched⟩ := BoundaryStates.extendFromPairTests _ closed pins tests
  exact (agrees_on_names (fun v live => matched (v,a v) (List.mem_map.mpr ⟨v,live,rfl⟩))).mp yes

def exactCheck (fs : Banks) : Bool := JointPhaseCover.covers (hull fs,fs)

theorem exactCheck_iff_majority {fs : Banks} (small : fs.length ≤ 4)
    (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    exactCheck fs = true ↔ MajorityClosed (Models fs) := by
  rw [exactCheck,JointPhaseCover.covers_spec _ _ small (hull_width fs)]
  refine ⟨fun back => ?_,fun closed _ yes => hull_reverse_of_majority width closed yes⟩
  intro a b c ha hb hc
  exact back _ (BinaryCoreSummary.widthTwo_majority (hull fs) (hull_width fs)
    a b c (hull_forward width ha) (hull_forward width hb) (hull_forward width hc))

theorem exactCheck_iff_aux {fs : Banks} (small : fs.length ≤ 4)
    (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    exactCheck fs = true ↔ ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a : Nat → Bool, GuardedCoreProjection.Projects g (names fs) a ↔ Models fs a := by
  rw [exactCheck_iff_majority small width]
  constructor
  · intro closed
    refine ⟨hull fs,hull_width fs,fun a => ?_⟩
    constructor
    · rintro ⟨b,model,keep⟩
      exact (agrees_on_names keep).mp (hull_reverse_of_majority width closed model)
    · intro model
      exact ⟨a,hull_forward width model,fun _ _ => rfl⟩
  · rintro ⟨g,thin,same⟩ a b c ha hb hc
    exact (same _).mp (BinaryCoreSummary.projected_majority g (names fs) thin
      a b c ((same _).mpr ha) ((same _).mpr hb) ((same _).mpr hc))

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (size : Nat)
    (uniform : ∀ a ∈ xs,(f a).length = size) : (xs.flatMap f).length = xs.length*size := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons,List.length_append,uniform a List.mem_cons_self]
    rw [ih (fun b hb => uniform b (List.mem_cons_of_mem _ hb))]
    simp [Nat.add_mul,Nat.add_comm]

theorem catalogue_count (fs : Banks) :
    (catalogue fs).length = 1 + 2*(names fs).length + (2*(names fs).length)^2 := by
  let ls := alphabet (names fs)
  have size : ls.length = 2*(names fs).length := by
    unfold ls alphabet
    rw [flat_length _ _ 2 (fun _ _ => rfl)]
    omega
  have once : (lists 1 ls).length = ls.length+1 := by
    change ([] :: ls.flatMap (fun l => (lists 0 ls).map (l :: ·))).length = _
    rw [List.length_cons,flat_length _ _ 1 (fun _ _ => rfl),Nat.mul_one]
  change ([] :: ls.flatMap (fun l => (lists 1 ls).map (l :: ·))).length = _
  rw [List.length_cons,flat_length ls (fun l => (lists 1 ls).map (l :: ·)) (lists 1 ls).length
    (fun _ _ => by simp),once,size]
  ring

end CanonicalResidual.BinaryBankHull
