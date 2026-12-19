import ResidualLinearTwoPinCofactor

namespace CanonicalResidual.LinearTwoPinMinimum

open Cslib.Logic.PL Finset DistinctSupports

private theorem surviving_filter (r : Row) (l : Literal Nat) (off : l ∉ r) :
    r.filter (fun t => decide (t ≠ l.negate)) = withoutNames r {l.1} := by
  apply List.filter_congr
  rintro ⟨v,b⟩ used
  rcases l with ⟨u,c⟩
  by_cases same : v = u
  · subst v
    cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]
  · cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]

theorem unit_leaves_width_two {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat} {a b : Bool}
    {l : Literal Nat} (unit : [l] ∈ f.restrictList (twoPins u v a b)) {d : Row}
    (present : d ∈ (f.restrictList (twoPins u v a b)).restrict l.1 l.2) : 2 ≤ (support d).card := by
  obtain ⟨r,hr,unitEq⟩ := restrict_view unit
  rw [HornPair.pins_pair] at unitEq
  have singletonSupport : support ([l] : Row) = {l.1} := by simp [DistinctSupports.support]
  have splitSupport : ({l.1} : Finset Nat) = support r \ {u,v} := by
    rw [← singletonSupport,unitEq,without_support]
  have anchorSub : support r ⊆ insert l.1 {u,v} := by
    intro x hx
    by_cases inside : x ∈ ({u,v} : Finset Nat)
    · exact Finset.mem_insert_of_mem inside
    · have named : x ∈ ({l.1} : Finset Nat) := splitSupport.symm ▸ Finset.mem_sdiff.mpr ⟨hx,inside⟩
      exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp named))
  have anchor : support r = insert l.1 {u,v} := by
    apply Finset.eq_of_subset_of_card_le anchorSub
    rw [(shape.1 r hr).2]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (DistinctSupports.card_pair u v) 1)
  obtain ⟨mid,hm,off,eq⟩ := CNF.mem_restrict.mp present
  obtain ⟨q,hq,midEq⟩ := restrict_view hm
  rw [HornPair.pins_pair] at midEq
  have apart : q ≠ r := by
    rintro rfl
    have same := midEq.trans unitEq.symm
    exact off (same.symm ▸ List.mem_cons_self)
  have rowEq : d = withoutNames mid {l.1} := by
    rw [← eq]
    exact surviving_filter mid l off
  have more : support d = support q \ support r := by
    rw [rowEq,without_support,midEq,without_support,anchor]
    ext w
    simp [and_assoc,and_left_comm,and_comm]
  have sizes := Finset.card_sdiff_add_card_inter (support q) (support r)
  have shared := shape.2 q hq r hr apart
  rw [(shape.1 q hq).2,← more] at sizes
  omega

theorem restrict_two_sat_of_six {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 6)
    (u v : Nat) (a b : Bool) : (f.restrictList (twoPins u v a b)).Satisfiable := by
  classical
  let g := f.restrictList (twoPins u v a b)
  have sizeG : g.length ≤ 6 := (CNF.length_restrictList_le ..).trans few
  by_cases anyUnit : ∃ l : Literal Nat, [l] ∈ g
  · obtain ⟨l,unit⟩ := anyUnit
    let h := g.restrict l.1 l.2
    let ps := [(u,a),(v,b),l]
    have after : f.restrictList ps = h := rfl
    have sizeH : h.length < g.length := CNF.length_restrict_lt unit List.mem_cons_self
    have fewH : h.toFinset.card ≤ 5 := by
      have upper := List.toFinset_card_le h
      omega
    have linear : Linear h.toFinset := after ▸ cofactor_linear shape ps
    have rest (d : Row) (hd : d ∈ h.toFinset) : 2 ≤ (support d).card ∧ (support d).card ≤ 3 := by
      have kept := List.mem_toFinset.mp hd
      exact ⟨unit_leaves_width_two shape unit kept,residual_at_most_three shape (after.symm ▸ kept)⟩
    obtain ⟨m,yes⟩ := (sat_toFinset h).mp (at_most_five_sat linear rest fewH)
    exact ⟨Function.update m l.1 l.2,by rwa [← CNF.eval_restrict]⟩
  · have fewG : g.toFinset.card ≤ 6 := (List.toFinset_card_le g).trans sizeG
    have rest (d : Row) (hd : d ∈ g.toFinset) : 2 ≤ (support d).card ∧ (support d).card ≤ 3 := by
      have kept := List.mem_toFinset.mp hd
      have low := two_pin_nonempty shape kept
      have eq := support_length_of_residual shape kept
      refine ⟨?_,residual_at_most_three shape kept⟩
      by_contra below
      have one : d.length = 1 := by omega
      obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
      exact anyUnit ⟨l,kept⟩
    exact (sat_toFinset g).mp (six_rows_sat (cofactor_linear shape _) rest fewG (two_pin_capacity shape u v a b))

theorem two_pin_freedom_of_six {f : CNF Nat} (shape : HornPair.LinearThree f) (few : f.length ≤ 6)
    {u v : Nat} (apart : u ≠ v) (a b : Bool) :
    ∃ model : Nat → Bool, f.eval model = true ∧ model u = a ∧ model v = b := by
  have distinct : ((twoPins u v a b).map Prod.fst).Nodup := by simp [twoPins,apart]
  obtain ⟨model,pins,yes⟩ := (CNF.satisfiable_restrictList_iff f distinct).mp (restrict_two_sat_of_six shape few u v a b)
  exact ⟨model,yes,pins _ List.mem_cons_self,pins _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem binary_entailment_needs_seven {f : CNF Nat} (shape : HornPair.LinearThree f)
    {u v : Nat} (apart : u ≠ v) {a b : Bool}
    (entails : ∀ model : Nat → Bool, f.eval model = true → model u = a ∨ model v = b) : 7 ≤ f.length := by
  by_contra tooShort
  obtain ⟨model,yes,first,second⟩ := two_pin_freedom_of_six shape (by omega) apart (!a) (!b)
  have impossible := entails model yes
  rw [first,second] at impossible
  cases a <;> cases b <;> simp_all

theorem six_rows_preserve_short_counterexample {f : CNF Nat} (shape : HornPair.LinearThree f)
    (few : f.length ≤ 6) {d : Row} (short : d.length ≤ 2) {before : Nat → Bool} (off : d.eval before = false) :
    ∃ model : Nat → Bool, f.eval model = true ∧ d.eval model = false := by
  have empty (a : Nat → Bool) : Clause.eval a ([] : Row) = false := rfl
  have onBoth (u v : Nat) : ∃ a : Nat → Bool, f.eval a = true ∧ a u = before u ∧ a v = before v := by
    by_cases same : u = v
    · subst v
      obtain ⟨a,yes,agree,_⟩ := two_pin_freedom_of_six shape few (show u ≠ u+1 by omega) (before u) false
      exact ⟨a,yes,agree,agree⟩
    · exact two_pin_freedom_of_six shape few same (before u) (before v)
  rcases d with _ | ⟨l,ls⟩
  · obtain ⟨a,yes,_⟩ := onBoth 0 0
    exact ⟨a,yes,rfl⟩
  rcases ls with _ | ⟨t,tail⟩
  · obtain ⟨a,yes,equal,_⟩ := onBoth l.1 l.1
    exact ⟨a,yes,by simpa only [Clause.eval_cons,Literal.eval,empty,equal] using off⟩
  · cases tail with
    | nil =>
      obtain ⟨a,yes,first,second⟩ := onBoth l.1 t.1
      exact ⟨a,yes,by simpa only [Clause.eval_cons,Literal.eval,empty,first,second] using off⟩
    | cons p more => simp at short

theorem no_short_consequence_from_six_sources {f g : CNF Nat} (shape : HornPair.LinearThree f)
    (source : g ⊆ f) (few : g.length ≤ 6) {d : Row} (short : d.length ≤ 2)
    (canFail : ∃ a : Nat → Bool, d.eval a = false) :
    ¬ (∀ a : Nat → Bool, g.eval a = true → d.eval a = true) := by
  rintro consequence
  obtain ⟨before,off⟩ := canFail
  obtain ⟨model,yes,miss⟩ := six_rows_preserve_short_counterexample
    ⟨fun r hr => shape.1 r (source hr),fun r hr s hs => shape.2 r (source hr) s (source hs)⟩ few short off
  exact Bool.false_ne_true (miss.symm.trans (consequence model yes))

def binaryEntailmentSizes : Set Nat := {k | ∃ f : CNF Nat, f.length = k ∧ HornPair.LinearThree f ∧ f.Satisfiable ∧
  ∃ (u v : Nat) (a b : Bool), u ≠ v ∧ ∀ model : Nat → Bool, f.eval model = true → model u = a ∨ model v = b}

theorem seven_is_minimum : IsLeast binaryEntailmentSizes 7 := by
  refine ⟨?_,?_⟩
  · refine ⟨LinearPivotUnitBinary.Controls.fixture false,rfl,LinearPivotUnitBinary.Controls.fixtures_linear false,
      LinearPivotUnitBinary.Controls.original_has_model,0,1,true,true,by decide,?_⟩
    intro a yes
    have applies := LinearPivotUnitBinary.Controls.original_entails_target a yes
    simpa [LinearPivotUnitBinary.Controls.target,Clause.eval_cons,Literal.eval] using applies
  · rintro _ ⟨f,rfl,linear,_,u,v,a,b,apart,entails⟩
    exact binary_entailment_needs_seven linear apart entails

end CanonicalResidual.LinearTwoPinMinimum
