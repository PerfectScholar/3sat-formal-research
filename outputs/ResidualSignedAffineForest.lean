import ResidualSignedAffineStamps

namespace CanonicalResidual.SignedAffineStamps

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)
open ProjectionWidth.CommonQuotient (rows rows_eval)

set_option maxHeartbeats 950000

def representative (es : Stamps) (e : Stamp) : Stamp :=
  (es.find? fun r => r.2.coeffs == e.2.coeffs).getD e

theorem representative_spec {es : Stamps} {e : Stamp} (live : e ∈ es) :
    representative es e ∈ es ∧ (representative es e).2.coeffs = e.2.coeffs := by
  unfold representative
  cases h : es.find? (fun r => r.2.coeffs == e.2.coeffs) with
  | none =>
    have off := List.find?_eq_none.mp h e live
    simp at off
  | some r =>
    have yes := List.find?_some (p := fun (r : Stamp) => r.2.coeffs == e.2.coeffs) h
    exact ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp yes⟩

theorem representative_same {es : Stamps} {e j : Stamp} (live : e ∈ es)
    (same : e.2.coeffs = j.2.coeffs) : representative es e = representative es j := by
  unfold representative
  rw [← same]
  cases h : es.find? (fun r => r.2.coeffs == e.2.coeffs) with
  | none =>
    have off := List.find?_eq_none.mp h e live
    simp at off
  | some r => rfl

def fixed (e : Stamp) : CNF Nat :=
  if e.2.coeffs.all (!·) then [[(e.1,e.2.rhs)]] else []

def links (e r : Stamp) : CNF Nat :=
  if (e.1 == r.1) && (e.2.rhs == r.2.rhs) then []
  else rows e.1 r.1 (e.2.rhs != r.2.rhs)

def rowsFor (es : Stamps) (e : Stamp) : CNF Nat := fixed e ++ links e (representative es e)

def forest (es : Stamps) : CNF Nat := es.flatMap (rowsFor es)

theorem links_exact (e r : Stamp) (a : Nat → Bool) :
    (links e r).eval a = true ↔ a e.1 = signedValue (a r.1) (e.2.rhs != r.2.rhs) := by
  by_cases skip : ((e.1 == r.1) && (e.2.rhs == r.2.rhs)) = true
  · have hx := Bool.and_eq_true_iff.mp skip
    have name : e.1 = r.1 := beq_iff_eq.mp hx.1
    have value : e.2.rhs = r.2.rhs := beq_iff_eq.mp hx.2
    simp [links,name,value,signedValue]
  · rw [links,ite_eq_right skip,rows_eval]

theorem fixed_exact (e : Stamp) (a : Nat → Bool) :
    (fixed e).eval a = true ↔ e.2.coeffs.all (!·) = true → a e.1 = e.2.rhs := by
  by_cases yes : e.2.coeffs.all (!·) = true
  · simp [fixed,yes,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  · simp [fixed,yes]

private theorem rowsFor_width (es : Stamps) (e : Stamp) : ∀ c ∈ rowsFor es e,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with onUnit | onLink
  · unfold fixed at onUnit
    split at onUnit
    · obtain rfl := List.mem_singleton.mp onUnit
      simp
    · simp at onUnit
  · unfold links at onLink
    split at onLink
    · simp at onLink
    · simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at onLink
      rcases onLink with rfl | rfl <;> exact le_rfl

theorem forest_width (es : Stamps) : ∀ c ∈ forest es,c.length ≤ 2 := by
  intro c used
  obtain ⟨e,_,found⟩ := List.mem_flatMap.mp used
  exact rowsFor_width es e c found

private theorem rowsFor_count (es : Stamps) (e : Stamp) : (rowsFor es e).length ≤ 3 := by
  have one : (fixed e).length ≤ 1 := by unfold fixed; split <;> simp
  have two : (links e (representative es e)).length ≤ 2 := by unfold links; split <;> simp [rows]
  rw [rowsFor,List.length_append]
  omega

theorem forest_count (es : Stamps) : (forest es).length ≤ 3 * es.length := by
  have cost (xs : Stamps) : (xs.flatMap (rowsFor es)).length ≤ 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons e rest ih =>
      have bound := rowsFor_count es e
      simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.mul_succ]
      omega
  exact cost es

theorem analyze_count (f : XORSAT.System) :
    (forest (analyze f).2).length ≤ 3 * (XORSAT.labels f).length := by
  have size : (analyze f).2.length = (XORSAT.labels f).length := by
    simp [analyze,stamps]
  rw [← size]
  exact forest_count _

private theorem stamp_used {f : XORSAT.System} {v : Nat} (live : v ∈ XORSAT.labels f) :
    stamp (certificate f).1 (XORSAT.labels f) v ∈ (analyze f).2 :=
  List.mem_map_of_mem live

theorem forest_sound {f : XORSAT.System} {a : Nat → Bool} (model : f.Holds a) :
    (forest (analyze f).2).eval a = true := by
  have live := (analyze_live f).mpr ⟨a,model⟩
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro e used
  have rep := representative_spec used
  obtain ⟨v,hv,equal⟩ := List.mem_map.mp (show e ∈ stamps f (certificate f).1 from used)
  obtain ⟨w,hw,atRep⟩ := List.mem_map.mp (show representative (analyze f).2 e ∈ stamps f (certificate f).1
    from rep.1)
  rw [rowsFor,CNF.eval_append,Bool.and_eq_true,fixed_exact,links_exact]
  constructor
  · intro zero
    subst e
    exact ((forced_exact f live hv _).mpr ⟨zero,rfl⟩) a model
  · rw [← atRep,← equal] at rep ⊢
    exact ((related_exact f live hv hw _).mpr ⟨rep.2.symm,rfl⟩) a model

private theorem reads {es : Stamps} {a : Nat → Bool} (model : (forest es).eval a = true)
    {e : Stamp} (used : e ∈ es) :
    (e.2.coeffs.all (!·) = true → a e.1 = e.2.rhs) ∧
    a e.1 = signedValue (a (representative es e).1) (e.2.rhs != (representative es e).2.rhs) := by
  have h := (CNF.eval_flatMap_eq_true_iff ..).mp model e used
  rwa [rowsFor,CNF.eval_append,Bool.and_eq_true,fixed_exact,links_exact] at h

private theorem equal_reps (value b c r : Bool) :
    signedValue value (b != r) = signedValue (signedValue value (c != r)) (b != c) := by
  cases value <;> cases b <;> cases c <;> cases r <;> rfl

theorem covers_relation {f : XORSAT.System} (live : (analyze f).1 = true) {x y : Nat}
    (hx : x ∈ XORSAT.labels f) (hy : y ∈ XORSAT.labels f) {flip : Bool}
    (law : ∀ a : Nat → Bool,f.Holds a → a x = signedValue (a y) flip)
    {a : Nat → Bool} (model : (forest (analyze f).2).eval a = true) : a x = signedValue (a y) flip := by
  let e := stamp (certificate f).1 (XORSAT.labels f) x
  let j := stamp (certificate f).1 (XORSAT.labels f) y
  let es := (analyze f).2
  obtain ⟨coeff,sign⟩ := (related_exact f live hx hy flip).mp law
  have coincide : representative es e = representative es j := representative_same (stamp_used hx) coeff
  have atX := (reads model (stamp_used hx)).2
  have atY := (reads model (stamp_used hy)).2
  change a x = signedValue (a (representative es e).1) (e.2.rhs != (representative es e).2.rhs) at atX
  change a y = signedValue (a (representative es j).1) (j.2.rhs != (representative es j).2.rhs) at atY
  rw [atX,atY,coincide,sign]
  exact equal_reps _ _ _ _

theorem covers_forced {f : XORSAT.System} (live : (analyze f).1 = true) {x : Nat} {b : Bool}
    (hx : x ∈ XORSAT.labels f) (law : ∀ a : Nat → Bool,f.Holds a → a x = b)
    {a : Nat → Bool} (model : (forest (analyze f).2).eval a = true) : a x = b := by
  obtain ⟨zero,sign⟩ := (forced_exact f live hx b).mp law
  exact ((reads model (stamp_used hx)).1 zero).trans sign

end CanonicalResidual.SignedAffineStamps

