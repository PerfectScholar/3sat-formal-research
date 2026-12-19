import ResidualTernaryPairBinaryConsequences

/-! Three clauses of at least two distinct names admit a common assignment. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL

set_option maxHeartbeats 830000

abbrev TwoNames (r : Clause Nat) : Prop :=
  ∃ l ∈ r, ∃ m ∈ r, l.1 ≠ m.1

private def PairWithin (r : Clause Nat) (x y : Nat) : Prop :=
  ∀ l ∈ r, l.1 = x ∨ l.1 = y

private theorem two_names_cover {r : Clause Nat} (two : TwoNames r) {x y : Nat}
    (within : PairWithin r x y) :
    (∃ l ∈ r, l.1 = x) ∧ (∃ l ∈ r, l.1 = y) := by
  obtain ⟨l,hl,m,hm,apart⟩ := two
  rcases within l hl with first | first <;> rcases within m hm with second | second
  · exact (apart (first.trans second.symm)).elim
  · exact ⟨⟨l,hl,first⟩,⟨m,hm,second⟩⟩
  · exact ⟨⟨m,hm,second⟩,⟨l,hl,first⟩⟩
  · exact (apart (first.trans second.symm)).elim

private theorem choose_or_pair {r s t : Clause Nat} (twoR : TwoNames r) (twoS : TwoNames s) (twoT : TwoNames t) :
    (∃ l ∈ r, ∃ m ∈ s, ∃ n ∈ t, l.1 ≠ m.1 ∧ l.1 ≠ n.1 ∧ m.1 ≠ n.1) ∨
      (∃ x y : Nat, x ≠ y ∧ PairWithin r x y ∧ PairWithin s x y ∧ PairWithin t x y) := by
  classical
  obtain ⟨l,hl,_,_,_⟩ := twoR
  obtain ⟨m,hm,d,hd,mD⟩ := twoS
  have pick : ∃ p ∈ s, l.1 ≠ p.1 := by
    by_cases apart : l.1 = m.1
    · exact ⟨d,hd,fun same => mD (apart.symm.trans same)⟩
    · exact ⟨m,hm,apart⟩
  obtain ⟨p,hp,apart⟩ := pick
  by_cases outT : ∃ n ∈ t, n.1 ≠ l.1 ∧ n.1 ≠ p.1
  · obtain ⟨n,hn,left,right⟩ := outT
    exact .inl ⟨l,hl,p,hp,n,hn,apart,left.symm,right.symm⟩
  have covered (row : Clause Nat) (no : ¬ ∃ n ∈ row, n.1 ≠ l.1 ∧ n.1 ≠ p.1) :
      PairWithin row l.1 p.1 := by
    intro n hn
    simpa only [not_ne_iff] using not_and_or.mp (fun both => no ⟨n,hn,both⟩)
  have withinT := covered t outT
  obtain ⟨⟨u,hu,uL⟩,⟨v,hv,vP⟩⟩ := two_names_cover twoT withinT
  by_cases outR : ∃ n ∈ r, n.1 ≠ l.1 ∧ n.1 ≠ p.1
  · obtain ⟨n,hn,left,right⟩ := outR
    exact .inl ⟨n,hn,p,hp,u,hu,right,by simpa only [uL] using left,by simp [uL,apart.symm]⟩
  by_cases outS : ∃ n ∈ s, n.1 ≠ l.1 ∧ n.1 ≠ p.1
  · obtain ⟨n,hn,left,right⟩ := outS
    exact .inl ⟨l,hl,n,hn,v,hv,left.symm,by simp [vP,apart],by simpa only [vP] using right⟩
  exact .inr ⟨l.1,p.1,apart,covered r outR,covered s outS,withinT⟩

private def valuesOn (x y : Nat) (p : Bool × Bool) : Nat → Bool :=
  fun n => if n = x then p.1 else if n = y then p.2 else false

private theorem two_name_failure_unique {r : Clause Nat} (two : TwoNames r)
    {x y : Nat} (apart : x ≠ y) (within : PairWithin r x y) {a b : Bool × Bool}
    (left : r.eval (valuesOn x y a) = false) (right : r.eval (valuesOn x y b) = false) : a = b := by
  obtain ⟨⟨u,hu,atX⟩,⟨v,hv,atY⟩⟩ := two_names_cover two within
  have tX (p : Bool × Bool) (fail : r.eval (valuesOn x y p) = false) :
      p.1 = !u.2 := by
    have no := (Clause.eval_eq_false_iff ..).mp fail u hu
    simpa only [valuesOn,atX,ite_true] using no
  have tY (p : Bool × Bool) (fail : r.eval (valuesOn x y p) = false) :
      p.2 = !v.2 := by
    have no := (Clause.eval_eq_false_iff ..).mp fail v hv
    simpa only [valuesOn,atY,ite_eq_right apart.symm,ite_true] using no
  exact Prod.ext ((tX a left).trans (tX b right).symm) ((tY a left).trans (tY b right).symm)

private theorem three_on_pair {r s t : Clause Nat}
    (twoR : TwoNames r) (twoS : TwoNames s) (twoT : TwoNames t)
    {x y : Nat} (apart : x ≠ y) (atR : PairWithin r x y) (atS : PairWithin s x y) (atT : PairWithin t x y) :
    ∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true ∧ t.eval a = true := by
  classical
  by_contra absent
  let failedBy (p : Bool × Bool) (i : Fin 3) : Prop :=
    if i = 0 then r.eval (valuesOn x y p) = false
    else if i = 1 then s.eval (valuesOn x y p) = false
    else t.eval (valuesOn x y p) = false
  have has (p : Bool × Bool) : ∃ i : Fin 3, failedBy p i := by
    cases first : r.eval (valuesOn x y p)
    · exact ⟨0,by simp [failedBy,first]⟩
    cases second : s.eval (valuesOn x y p)
    · exact ⟨1,by simp [failedBy,second]⟩
    cases third : t.eval (valuesOn x y p)
    · exact ⟨2,by simp [failedBy,third]⟩
    · exact (absent ⟨_,first,second,third⟩).elim
  let rule (p : Bool × Bool) : Fin 3 := (has p).choose
  have inj : Function.Injective rule := by
    intro a b same
    have ha : failedBy a (rule a) := (has a).choose_spec
    have hb : failedBy b (rule a) := same.symm ▸ (has b).choose_spec
    generalize code : rule a = i at ha hb
    fin_cases i
    · exact two_name_failure_unique twoR apart atR (by simpa [failedBy] using ha) (by simpa [failedBy] using hb)
    · exact two_name_failure_unique twoS apart atS (by simpa [failedBy] using ha) (by simpa [failedBy] using hb)
    · exact two_name_failure_unique twoT apart atT (by simpa [failedBy] using ha) (by simpa [failedBy] using hb)
  have impossible := Fintype.card_le_of_injective rule inj
  norm_num at impossible

theorem choose_three {r s t : Clause Nat} (twoR : TwoNames r) (twoS : TwoNames s) (twoT : TwoNames t) :
    ∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true ∧ t.eval a = true := by
  rcases choose_or_pair twoR twoS twoT with ⟨l,hl,m,hm,n,hn,lm,ln,mn⟩ | ⟨x,y,apart,atR,atS,atT⟩
  · let a (v : Nat) := if v = l.1 then l.2 else if v = m.1 then m.2 else n.2
    refine ⟨a,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [a]⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,by simp [a,lm.symm]⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨n,hn,by simp [a,ln.symm,mn.symm]⟩⟩
  · exact three_on_pair twoR twoS twoT apart atR atS atT

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples
