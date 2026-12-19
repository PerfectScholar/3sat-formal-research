import ResidualSharedMinorityTail
import ResidualCrossingProjectionComplexity

/-! A pair of pivots can share a signal when their entire external guards agree. -/
namespace CanonicalResidual.SemanticMinorityGuards

open Cslib.Logic.PL Cslib.Complexity
open SharedMinorityTail (Assignment Orientation eraseName impose signalValue sharedCNF sharedCNF_eval)

abbrev Pivot := Literal Nat

def flip (l : Pivot) : Pivot := (l.1,!l.2)

def minority (v : Pivot) (r : Clause Nat) : Bool := r.contains (flip v)

def profile (f : CNF Nat) (v : Pivot) : CNF Nat :=
  (f.filter (minority v)).map (eraseName v.1)

def trim (f : CNF Nat) (v : Pivot) : CNF Nat := f.filter (fun r => !(minority v r))

structure Proper (f : CNF Nat) (v w : Pivot) : Prop where
  noMajority : ∀ r ∈ f, minority v r = true → v ∉ r
  external : ∀ r ∈ f, minority v r = true → ∀ l ∈ eraseName v.1 r, l.1 ≠ w.1

structure EquivalentPair (f : CNF Nat) (v w : Pivot) : Prop where
  different : v.1 ≠ w.1
  left : Proper f v w
  right : Proper f w v
  same : ∀ a : Assignment, (profile f v).eval a = (profile f w).eval a

def orientation (v w : Pivot) : Orientation := fun u =>
  if u = v.1 then some v.2 else if u = w.1 then some w.2 else none

@[simp] theorem orientation_left (v w : Pivot) : orientation v w v.1 = some v.2 := by simp [orientation]

@[simp] theorem orientation_right {v w : Pivot} (different : v.1 ≠ w.1) :
    orientation v w w.1 = some w.2 := by simp [orientation,Ne.symm different]

private theorem flipped_of_ne {a b : Bool} (different : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem erase_free {v : Nat} {r : Clause Nat} {l : Pivot} (used : l ∈ eraseName v r) : l.1 ≠ v := by
  simpa only [bne_iff_ne] using (List.mem_filter.mp used).2

private theorem mem_erased {v : Nat} {r : Clause Nat} {l : Pivot} (used : l ∈ r) (other : l.1 ≠ v) :
    l ∈ eraseName v r := List.mem_filter.mpr ⟨used,by simp [other]⟩

theorem mem_profile {f : CNF Nat} {v : Pivot} {t : Clause Nat} : t ∈ profile f v ↔
    ∃ r ∈ f, minority v r = true ∧ eraseName v.1 r = t := by
  simp [profile,List.mem_map,List.mem_filter, and_assoc]

theorem profile_width {f : CNF Nat} {v : Pivot} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ t ∈ profile f v, t.length ≤ 2 := by
  intro t used
  obtain ⟨r,inF,neg,rfl⟩ := mem_profile.mp used
  have smaller : (eraseName v.1 r).length < r.length := by
    apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
    intro same
    have keepAll := List.length_filter_eq_length_iff.mp same
    have occurrence : flip v ∈ r := List.contains_iff_mem.mp neg
    simpa [flip] using keepAll (flip v) occurrence
  have := width r inF
  omega

private theorem row_when_guard_true {r : Clause Nat} {p : Pivot} {a : Assignment}
    (tail : (eraseName p.1 r).eval a = true) : r.eval a = true := by
  obtain ⟨l,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp tail
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp used).1,holds⟩

private theorem tail_when_pivot_active {r : Clause Nat} {v : Pivot} {a : Assignment}
    (noMajority : v ∉ r) (active : a v.1 = v.2) (sat : r.eval a = true) :
    (eraseName v.1 r).eval a = true := by
  obtain ⟨l,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp sat
  have outside : l.1 ≠ v.1 := by
    intro same
    have sign : l.2 = v.2 := holds.symm.trans (same ▸ active)
    exact noMajority (Prod.ext same sign ▸ used)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,mem_erased used outside,holds⟩

private theorem profile_active {f : CNF Nat} {v w : Pivot} {a : Assignment} (valid : Proper f v w)
    (active : a v.1 = v.2) (sat : ∀ r ∈ f, minority v r = true → r.eval a = true) :
    (profile f v).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro t used
  obtain ⟨r,inF,neg,rfl⟩ := mem_profile.mp used
  exact tail_when_pivot_active (valid.noMajority r inF neg) active (sat r inF neg)

private theorem profile_forces {f : CNF Nat} {v w : Pivot} {a : Assignment} (valid : Proper f v w)
    (sat : f.eval a = true) (guardFalse : (profile f v).eval a = false) : a v.1 = !v.2 := by
  apply flipped_of_ne
  intro active
  have impossible := profile_active valid active (fun r used _ => (CNF.eval_eq_true_iff ..).mp sat r used)
  simp [guardFalse] at impossible

private theorem lift_tail {f : CNF Nat} {v w : Pivot} {r : Clause Nat} {a b : Assignment}
    (valid : Proper f v w) (used : r ∈ f) (neg : minority v r = true)
    (left : ∀ u ≠ v.1, u ≠ w.1 → b u = a u)
    (on : (profile f v).eval a = true) : r.eval b = true := by
  have t := (CNF.eval_eq_true_iff ..).mp on (eraseName v.1 r) (mem_profile.mpr ⟨r,used,neg,rfl⟩)
  obtain ⟨l,inTail,holds⟩ := (Clause.eval_eq_true_iff ..).mp t
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp inTail).1,
    (left _ (erase_free inTail) (valid.external r used neg l inTail)).trans holds⟩

private theorem canonical_model {f : CNF Nat} {v w : Pivot} {a : Assignment}
    (valid : EquivalentPair f v w) (sat : f.eval a = true) :
    f.eval (impose (orientation v w) ((profile f v).eval a) a) = true := by
  cases signal : (profile f v).eval a with
  | false =>
    have left := profile_forces valid.left sat signal
    have right := profile_forces valid.right sat ((valid.same a).symm.trans signal)
    have same : impose (orientation v w) false a = a := by
      funext u
      by_cases x : u = v.1
      · subst u
        simpa [impose,signalValue] using left.symm
      · by_cases y : u = w.1
        · subst u
          simpa [impose,signalValue,orientation_right valid.different] using right.symm
        · simp [impose,orientation,x,y]
    rwa [same]
  | true =>
    let b := impose (orientation v w) true a
    have left : b v.1 = v.2 := by simp [b,impose,signalValue]
    have right : b w.1 = w.2 := by simp [b,impose,signalValue,orientation_right valid.different]
    have outside (u : Nat) (x : u ≠ v.1) (y : u ≠ w.1) : b u = a u := by
      simp [b,impose,orientation,x,y]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat r used)
    have chosen (p q : Pivot) (side : Proper f p q) (own : l.1 = p.1) (active : b p.1 = p.2)
        (same : ∀ u ≠ p.1, u ≠ q.1 → b u = a u) (guardTrue : (profile f p).eval a = true) :
        r.eval b = true := by
      by_cases sign : l.2 = p.2
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,by rw [own,sign,active]⟩
      · have isNeg : l = flip p := Prod.ext own (flipped_of_ne sign)
        exact lift_tail side used (List.contains_iff_mem.mpr (isNeg ▸ seen)) same guardTrue
    by_cases x : l.1 = v.1
    · exact chosen v w valid.left x left outside signal
    · by_cases y : l.1 = w.1
      · exact chosen w v valid.right y right (fun u y x => outside u x y) ((valid.same a).symm.trans signal)
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,(outside _ x y).trans holds⟩

def aliased (f : CNF Nat) (v w : Pivot) : CNF Nat :=
  sharedCNF (trim f w) (orientation v w) v.1

private theorem trim_mem {f : CNF Nat} {w : Pivot} {r : Clause Nat} : r ∈ trim f w ↔
    r ∈ f ∧ minority w r = false := by simp [trim,List.mem_filter]

theorem alias_exact {f : CNF Nat} {v w : Pivot} (valid : EquivalentPair f v w) (ext : Assignment) :
    (∃ b : Assignment, (aliased f v w).eval b = true ∧ ∀ u ≠ v.1, u ≠ w.1 → b u = ext u) ↔
      ∃ b : Assignment, f.eval b = true ∧ ∀ u ≠ v.1, u ≠ w.1 → b u = ext u := by
  constructor
  · rintro ⟨b,sat,agree⟩
    let a := impose (orientation v w) (b v.1) b
    have kept : (trim f w).eval a = true := (sharedCNF_eval ..).mp sat
    have pSat (r : Clause Nat) (used : r ∈ f) (neg : minority v r = true) : r.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mp kept r
      apply trim_mem.mpr
      refine ⟨used,?_⟩
      apply Bool.eq_false_iff.mpr
      intro conflict
      have tail := mem_erased (List.contains_iff_mem.mp conflict) (Ne.symm valid.different)
      exact valid.left.external r used neg (flip w) tail rfl
    refine ⟨a,?_,fun u x y => ?_⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      cases neg : minority w r with
      | false => exact (CNF.eval_eq_true_iff ..).mp kept r (trim_mem.mpr ⟨used,neg⟩)
      | true =>
        cases signal : b v.1 with
        | false =>
          have off : a w.1 = !w.2 := by simp [a,impose,signal,signalValue,orientation_right valid.different]
          exact (Clause.eval_eq_true_iff ..).mpr ⟨flip w,List.contains_iff_mem.mp neg,off⟩
        | true =>
          have on : a v.1 = v.2 := by simp [a,impose,signal,signalValue]
          have guard := (valid.same a).symm.trans (profile_active valid.left on pSat)
          exact row_when_guard_true ((CNF.eval_eq_true_iff ..).mp guard _ (mem_profile.mpr ⟨r,used,neg,rfl⟩))
    · simpa [a,impose,orientation,x,y] using agree u x y
  · rintro ⟨a,sat,agree⟩
    let bit := (profile f v).eval a
    let b := Function.update a v.1 bit
    have lifted : impose (orientation v w) (b v.1) b = impose (orientation v w) bit a := by
      funext u
      by_cases x : u = v.1
      · subst u
        simp [impose,b]
      · simp [impose,b,Function.update_of_ne x]
    refine ⟨b,(sharedCNF_eval ..).mpr ?_,fun u x y => ?_⟩
    · rw [lifted]
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      exact (CNF.eval_eq_true_iff ..).mp (canonical_model valid sat) r (trim_mem.mp used).1
    · simpa only [b,Function.update_of_ne x] using agree u x y

theorem alias_sat {f : CNF Nat} {v w : Pivot} (valid : EquivalentPair f v w) :
    (aliased f v w).Satisfiable ↔ f.Satisfiable := by
  constructor <;> rintro ⟨a,ok⟩
  · obtain ⟨b,sat,_⟩ := (alias_exact valid a).mp ⟨a,ok,fun _ _ _ => rfl⟩
    exact ⟨b,sat⟩
  · obtain ⟨b,sat,_⟩ := (alias_exact valid a).mpr ⟨a,ok,fun _ _ _ => rfl⟩
    exact ⟨b,sat⟩

end CanonicalResidual.SemanticMinorityGuards

#print axioms CanonicalResidual.SemanticMinorityGuards.profile_width
#print axioms CanonicalResidual.SemanticMinorityGuards.alias_exact
