import ResidualBoundedPivot

/-! Pivots with a common negative guard can use one Boolean signal. -/
namespace CanonicalResidual.SharedMinorityTail

open Cslib.Logic.PL

abbrev Orientation := Nat → Option Bool
abbrev Assignment := Nat → Bool

def eraseName (v : Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 != v)

structure GuardRow (v : Nat) (sign : Bool) (tail r : Clause Nat) : Prop where
  negative : (v,!sign) ∈ r
  noPositive : (v,sign) ∉ r
  erased : eraseName v r = tail

structure SharedGuard (f : CNF Nat) (tail : Clause Nat) (orient : Orientation) : Prop where
  tailFree : ∀ l ∈ tail, orient l.1 = none
  witnessed : ∀ v sign, orient v = some sign → ∃ r ∈ f, GuardRow v sign tail r
  guarded : ∀ r ∈ f, ∀ v sign, orient v = some sign → (v,!sign) ∈ r → GuardRow v sign tail r

def signalValue (signal sign : Bool) : Bool := if signal then sign else !sign

def impose (orient : Orientation) (signal : Bool) (a : Assignment) : Assignment :=
  fun v => (orient v).elim (a v) (signalValue signal)

def renameLiteral (orient : Orientation) (rep : Nat) (l : Literal Nat) : Literal Nat :=
  (orient l.1).elim l (fun sign => (rep,l.2 == sign))

def sharedCNF (f : CNF Nat) (orient : Orientation) (rep : Nat) : CNF Nat :=
  f.map (List.map (renameLiteral orient rep))

private theorem value_eq (signal sign required : Bool) :
    signalValue signal sign = required ↔ signal = (required == sign) := by
  cases signal <;> cases sign <;> cases required <;> decide

private theorem renameLiteral_holds (orient : Orientation) (rep : Nat) (a : Assignment) (l : Literal Nat) :
    a (renameLiteral orient rep l).1 = (renameLiteral orient rep l).2 ↔
      impose orient (a rep) a l.1 = l.2 := by
  cases lookup : orient l.1 with
  | none => simp [renameLiteral,impose,lookup]
  | some sign =>
    simpa only [renameLiteral,impose,lookup,Option.elim_some] using (value_eq (a rep) sign l.2).symm

theorem sharedCNF_eval (f : CNF Nat) (orient : Orientation) (rep : Nat) (a : Assignment) :
    (sharedCNF f orient rep).eval a = true ↔ f.eval (impose orient (a rep) a) = true := by
  have rows (r : Clause Nat) : Clause.eval a (r.map (renameLiteral orient rep)) = true ↔
      r.eval (impose orient (a rep) a) = true := by
    simp only [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨_,seen,holds⟩
      obtain ⟨l,used,rfl⟩ := List.mem_map.mp seen
      exact ⟨l,used,(renameLiteral_holds orient rep a l).mp holds⟩
    · rintro ⟨l,used,holds⟩
      exact ⟨_,List.mem_map_of_mem used,(renameLiteral_holds orient rep a l).mpr holds⟩
  simp only [sharedCNF,CNF.eval_eq_true_iff]
  constructor
  · intro holds r used
    exact (rows r).mp (holds _ (List.mem_map_of_mem used))
  · intro holds r used
    obtain ⟨source,original,rfl⟩ := List.mem_map.mp used
    exact (rows source).mpr (holds source original)

private theorem guard_restricts {v : Nat} {sign : Bool} {tail r : Clause Nat} {a : Assignment}
    (guard : GuardRow v sign tail r) (sat : r.eval a = true) (falseTail : tail.eval a = false) : a v = !sign := by
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp sat
  rcases l with ⟨w,b⟩
  by_cases same : w = v
  · subst w
    have different : b ≠ sign := fun equal => guard.noPositive (equal ▸ used)
    have opposite : b = !sign := by cases b <;> cases sign <;> simp_all
    exact yes.trans opposite
  · have inTail : (w,b) ∈ tail := by
      rw [← guard.erased]
      exact List.mem_filter.mpr ⟨used,by simp [same]⟩
    have impossible := (Clause.eval_eq_true_iff ..).mpr ⟨(w,b),inTail,yes⟩
    rw [falseTail] at impossible
    cases impossible

theorem impose_shared_guard {f : CNF Nat} {tail : Clause Nat} {orient : Orientation}
    (common : SharedGuard f tail orient) {a : Assignment} (sat : f.eval a = true) :
    f.eval (impose orient (tail.eval a) a) = true := by
  cases value : tail.eval a with
  | false =>
    have same : impose orient false a = a := by
      funext v
      cases lookup : orient v with
      | none => simp [impose,lookup]
      | some sign =>
        obtain ⟨r,used,guard⟩ := common.witnessed v sign lookup
        have rowSat := (CNF.eval_eq_true_iff ..).mp sat r used
        have bit := guard_restricts guard rowSat value
        simpa [impose,lookup,signalValue] using bit.symm
    rwa [same]
  | true =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨⟨v,s⟩,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat r used)
    cases lookup : orient v with
    | none => exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),seen,by simpa [impose,lookup] using yes⟩
    | some direction =>
      by_cases sameSign : s = direction
      · subst s
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,direction),seen,by simp [impose,lookup,signalValue]⟩
      · have opposite : s = !direction := by cases s <;> cases direction <;> simp_all
        have guard := common.guarded r used v direction lookup (opposite ▸ seen)
        obtain ⟨l,inTail,holds⟩ := (Clause.eval_eq_true_iff ..).mp value
        have inRow : l ∈ r := by rw [← guard.erased] at inTail; exact (List.mem_filter.mp inTail).1
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,by simpa [impose,common.tailFree l inTail] using holds⟩

theorem sharedCNF_exact {f : CNF Nat} {tail : Clause Nat} {orient : Orientation} {rep : Nat}
    (common : SharedGuard f tail orient) (active : (orient rep).isSome = true) (a : Assignment) :
    (∃ b : Assignment, (sharedCNF f orient rep).eval b = true ∧ ∀ v, orient v = none → b v = a v) ↔
      ∃ b : Assignment, f.eval b = true ∧ ∀ v, orient v = none → b v = a v := by
  constructor
  · rintro ⟨b,sat,agree⟩
    refine ⟨impose orient (b rep) b,(sharedCNF_eval ..).mp sat,?_⟩
    intro v free
    simpa only [impose,free,Option.elim_none] using agree v free
  · rintro ⟨old,sat,agree⟩
    let b := Function.update old rep (tail.eval old)
    have other (v : Nat) (free : orient v = none) : v ≠ rep := by
      intro same
      subst v
      simp [free] at active
    have lift : impose orient (b rep) b = impose orient (tail.eval old) old := by
      funext v
      cases lookup : orient v with
      | none => simp [impose,lookup,b,Function.update_of_ne (other v lookup)]
      | some direction => simp [impose,lookup,b]
    refine ⟨b,(sharedCNF_eval ..).mpr ?_,fun v free => ?_⟩
    · rw [lift]
      exact impose_shared_guard common sat
    · simpa only [b,Function.update_of_ne (other v free)] using agree v free

theorem sharedCNF_sat {f : CNF Nat} {tail : Clause Nat} {orient : Orientation} {rep : Nat}
    (common : SharedGuard f tail orient) (active : (orient rep).isSome = true) :
    (sharedCNF f orient rep).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,sat⟩
    exact ⟨_,(sharedCNF_eval ..).mp sat⟩
  · rintro ⟨a,sat⟩
    obtain ⟨b,yes,_⟩ := (sharedCNF_exact common active a).mpr ⟨a,sat,fun _ _ => rfl⟩
    exact ⟨b,yes⟩

theorem singleton_true_identity (f : CNF Nat) (v : Nat) :
    sharedCNF f (fun w => if w = v then some true else none) v = f := by
  unfold sharedCNF
  have row (r : Clause Nat) : r.map (renameLiteral (fun w => if w = v then some true else none) v) = r := by
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left
    rintro ⟨w,sign⟩ _
    by_cases same : w = v <;> simp [renameLiteral,same]
  conv_rhs => rw [← List.map_id f]
  exact List.map_congr_left (fun r _ => row r)

end CanonicalResidual.SharedMinorityTail

#print axioms CanonicalResidual.SharedMinorityTail.sharedCNF_exact
#print axioms CanonicalResidual.SharedMinorityTail.singleton_true_identity
