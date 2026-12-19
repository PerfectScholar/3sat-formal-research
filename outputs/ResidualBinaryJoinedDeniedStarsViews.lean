import ResidualBinaryJoinedDeniedStars

namespace CanonicalResidual.BinaryJoinedDeniedStars

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head)
open BinaryOneHotShortening (base base_width)

set_option maxRecDepth 19000
set_option maxHeartbeats 2550000

def restrictFalse (f : Rows) (l : Lit) : Rows := f.restrict l.1 (!l.2)

def trimmed (r : Row) (l : Lit) : Row := r.filter (· ≠ l)

def shortAt (f : Rows) (h : Head) : Rows :=
  base (restrictFalse (restrictFalse f h.1) h.2)

theorem mem_restrict_false {f : Rows} {l : Lit} {r : Row} :
    r ∈ restrictFalse f l ↔ ∃ s ∈ f,l.negate ∉ s ∧ trimmed s l = r := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [restrictFalse,CNF.mem_restrict,trimmed,Std.Sat.Literal.negate]

private theorem trim_sub {r : Row} {l : Lit} : (trimmed r l).Sublist r := List.filter_sublist

private theorem trim_clean {r : Row} {l : Lit} (no : l ∉ r) : trimmed r l = r := by
  apply List.filter_eq_self.mpr
  intro z hz
  exact decide_eq_true_eq.mpr (fun same => no (same ▸ hz))

private theorem trim_drops {r : Row} {l : Lit} (used : l ∈ r) : (trimmed r l).length < r.length := by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨l,used,by simp⟩

private theorem trim_eval (r : Row) {l : Lit} {a : Nat → Bool} (off : Literal.eval a l = false) :
    (trimmed r l).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨x,hx,model⟩
    exact ⟨x,trim_sub.subset hx,model⟩
  · rintro ⟨x,hx,model⟩
    have apart : x ≠ l := by
      intro same
      subst x
      exact Bool.false_ne_true (off.symm.trans ((Literal.eval_eq_true_iff ..).mpr model))
    exact ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true_eq.mpr apart⟩,model⟩

private theorem force_opposite {a : Nat → Bool} {l : Lit} (off : Literal.eval a l = false) :
    a l.negate.1 = l.negate.2 := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases ha : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]

private theorem pinned_row_small {h : Head} {r : Row} (wide : r.length ≤ 3)
    (included : r.length ≤ 2 ∨ h.1 ∈ r ∨ h.2 ∈ r) :
    (trimmed (trimmed r h.1) h.2).length ≤ 2 := by
  have one : (trimmed r h.1).length ≤ r.length := trim_sub.length_le
  have two : (trimmed (trimmed r h.1) h.2).length ≤ (trimmed r h.1).length := trim_sub.length_le
  rcases included with small | first | second
  · exact two.trans (one.trans small)
  · have drop := trim_drops first
    omega
  · by_cases same : h.2 = h.1
    · have drop := trim_drops (same ▸ second)
      omega
    · have still : h.2 ∈ trimmed r h.1 := List.mem_filter.mpr ⟨second,decide_eq_true_eq.mpr same⟩
      have drop := trim_drops still
      omega

theorem short_selected {f : Rows} {h : Head} {a : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (off : denied a h) :
    (shortAt f h).eval a = true ↔ selected a f h := by
  constructor
  · intro sat r hr chosen
    by_cases satFirst : h.1.negate ∈ r
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨_,satFirst,force_opposite off.1⟩
    · by_cases satLast : h.2.negate ∈ r
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨_,satLast,force_opposite off.2⟩
      · have one : trimmed r h.1 ∈ restrictFalse f h.1 := mem_restrict_false.mpr ⟨r,hr,satFirst,rfl⟩
        have still : h.2.negate ∉ trimmed r h.1 := fun used => satLast (trim_sub.subset used)
        have two : trimmed (trimmed r h.1) h.2 ∈ restrictFalse (restrictFalse f h.1) h.2 :=
          mem_restrict_false.mpr ⟨_,one,still,rfl⟩
        have narrow := pinned_row_small (width r hr) chosen
        have visible : trimmed (trimmed r h.1) h.2 ∈ shortAt f h :=
          List.mem_filter.mpr ⟨two,decide_eq_true_eq.mpr narrow⟩
        have model := (CNF.eval_eq_true_iff ..).mp sat _ visible
        rwa [trim_eval _ off.2,trim_eval _ off.1] at model
  · intro source
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have small := base_width _ r used
    obtain ⟨q,hq,_,rfl⟩ := mem_restrict_false.mp (List.mem_filter.mp used).1
    obtain ⟨p,hp,_,rfl⟩ := mem_restrict_false.mp hq
    rw [trim_eval _ off.2,trim_eval _ off.1]
    apply source p hp
    by_cases thin : p.length ≤ 2
    · exact .inl thin
    · by_cases first : h.1 ∈ p
      · exact .inr (.inl first)
      · by_cases second : h.2 ∈ p
        · exact .inr (.inr second)
        · rw [trim_clean first,trim_clean second] at small
          exact (thin small).elim

theorem shared_cofactor_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (h : Head) (a : Nat → Bool) :
    (packet (gather f) h).eval a = true ↔ denied a h ∧ (shortAt f h).eval a = true := by
  rw [packet_selected width]
  exact and_congr_right fun fixed => (short_selected width fixed).symm

private theorem short_name_away {f : Rows} {h : Head} {v : Nat}
    (used : v ∈ (shortAt f h).vars) : v ≠ h.1.1 ∧ v ≠ h.2.1 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  have inner := (List.mem_filter.mp hr).1
  have last : v ≠ h.2.1 := CNF.fst_ne_of_mem_restrict inner lit
  obtain ⟨old,early,_,rfl⟩ := CNF.mem_restrict.mp inner
  have first : v ≠ h.1.1 := CNF.fst_ne_of_mem_restrict early (List.mem_filter.mp lit).1
  exact ⟨first,last⟩

theorem packet_sat_iff_short {f : Rows} {h : Head} (width : ∀ r ∈ f,r.length ≤ 3)
    (separate : h.1.1 ≠ h.2.1) : (packet (gather f) h).Satisfiable ↔ (shortAt f h).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,((shared_cofactor_exact width h a).mp model).2⟩
  · rintro ⟨a,model⟩
    let out := Function.update (Function.update a h.2.1 (!h.2.2)) h.1.1 (!h.1.2)
    have keep (v : Nat) (hv : v ∈ (shortAt f h).vars) : out v = a v := by
      obtain ⟨left,right⟩ := short_name_away hv
      simp only [out,Function.update_of_ne left,Function.update_of_ne right]
    have agrees (l : Lit) (bit : out l.1 = !l.2) : Literal.eval out l = false := by
      obtain ⟨v,b⟩ := l
      cases b <;> simp_all [Literal.eval]
    refine ⟨out,(shared_cofactor_exact width h out).mpr ⟨?_,(CNF.eval_congr keep).trans model⟩⟩
    exact ⟨agrees h.1 (Function.update_self ..),
      agrees h.2 (by simp [out,Function.update_of_ne separate.symm])⟩

theorem refusals_agree {f : Rows} {h : Head} (width : ∀ r ∈ f,r.length ≤ 3)
    (separate : h.1.1 ≠ h.2.1) : refuses (gather f) h = !TwoSAT.solve (shortAt f h) := by
  unfold refuses
  congr 1
  apply Bool.eq_iff_iff.mpr
  have thin : ∀ r ∈ shortAt f h,r.length ≤ 2 := base_width _
  rw [TwoSAT.solve_eq_true_iff_mem,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,mem_TwoSAT,
     and_iff_right (packet_width f h),and_iff_right thin]
  exact packet_sat_iff_short width separate

#print axioms short_selected
#print axioms shared_cofactor_exact
#print axioms packet_sat_iff_short
#print axioms refusals_agree

end CanonicalResidual.BinaryJoinedDeniedStars
