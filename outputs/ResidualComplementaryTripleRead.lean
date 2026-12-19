import ResidualComplementaryTriple

/-! Read and normalize the three private variables without depending on names or literal order. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL

abbrev Anchor := Literal Nat × Literal Nat × Literal Nat
abbrev Link := Literal Nat × Inner

def headRow (k : Anchor) : Clause Nat := [k.1,k.2.1,k.2.2]

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def names (k : Anchor) : List Nat := (headRow k).map Prod.fst

def distinct (k : Anchor) : Bool :=
  (k.1.1 != k.2.1.1) && (k.1.1 != k.2.2.1) && (k.2.1.1 != k.2.2.1)

theorem distinct_exact {k : Anchor} : distinct k = true ↔
    k.1.1 ≠ k.2.1.1 ∧ k.1.1 ≠ k.2.2.1 ∧ k.2.1.1 ≠ k.2.2.1 := by
  simp [distinct,and_assoc]

def privateName (k : Anchor) (n : Nat) : Bool := (names k).contains n

def innerLits (k : Anchor) (r : Clause Nat) : Clause Nat := r.filter (fun l => privateName k l.1)

def outerLits (k : Anchor) (r : Clause Nat) : Clause Nat := r.filter (fun l => !privateName k l.1)

def normalize (k : Anchor) (l : Literal Nat) : Literal Nat :=
  if l.1 == k.1.1 then (0,l.2 == k.1.2)
  else if l.1 == k.2.1.1 then (1,l.2 == k.2.1.2)
  else (2,l.2 == k.2.2.2)

def readPhase (k : Anchor) (a : Nat → Bool) : Phase := (k.1.eval a,k.2.1.eval a,k.2.2.eval a)

private theorem cancel_sign (a b s : Bool) : ((a == s) == (b == s)) = (a == b) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem normal_eval (k : Anchor) (a : Nat → Bool) (l : Literal Nat) (inside : privateName k l.1 = true) :
    (atPhase (readPhase k a) (normalize k l).1 == (normalize k l).2) = l.eval a := by
  by_cases p : l.1 = k.1.1
  · simp only [normalize,p,beq_self_eq_true,ite_true,atPhase,readPhase,Literal.eval]
    exact cancel_sign ..
  have pFalse : (l.1 == k.1.1) = false := by simp [p]
  by_cases q : l.1 = k.2.1.1
  · have qTrue : (l.1 == k.2.1.1) = true := beq_iff_eq.mpr q
    simp only [normalize,pFalse,qTrue,Bool.false_eq_true,ite_false,ite_true]
    change ((a k.2.1.1 == k.2.1.2) == (l.2 == k.2.1.2)) = (a l.1 == l.2)
    rw [q,cancel_sign]
  have qFalse : (l.1 == k.2.1.1) = false := by simp [q]
  have rest : l.1 = k.2.2.1 := by simpa [privateName,names,headRow,p,q] using inside
  simp only [normalize,pFalse,qFalse,Bool.false_eq_true,ite_false]
  change ((a k.2.2.1 == k.2.2.2) == (l.2 == k.2.2.2)) = (a l.1 == l.2)
  rw [rest,cancel_sign]

theorem normalize_bound (k : Anchor) (l : Literal Nat) : (normalize k l).1 < 3 := by
  unfold normalize
  split
  · exact (by decide : 0 < 3)
  · split
    · exact (by decide : 1 < 3)
    · exact (by decide : 2 < 3)

def setPhase (k : Anchor) (s : Phase) (base : Nat → Bool) (n : Nat) : Bool :=
  if n == k.1.1 then s.1 == k.1.2
  else if n == k.2.1.1 then s.2.1 == k.2.1.2
  else if n == k.2.2.1 then s.2.2 == k.2.2.2
  else base n

theorem setPhase_external {k : Anchor} {s : Phase} {base : Nat → Bool} {n : Nat} (outside : privateName k n = false) :
    setPhase k s base n = base n := by
  have different : n ≠ k.1.1 ∧ n ≠ k.2.1.1 ∧ n ≠ k.2.2.1 := by simpa [privateName,names,headRow] using outside
  simp [setPhase,different.1,different.2.1,different.2.2]

theorem setPhase_read {k : Anchor} (apart : distinct k = true) (s : Phase) (base : Nat → Bool) :
    readPhase k (setPhase k s base) = s := by
  obtain ⟨a,b,c⟩ := distinct_exact.mp apart
  obtain ⟨x,y,z⟩ := s
  have sign (u v : Bool) : ((u == v) == v) = u := by cases u <;> cases v <;> rfl
  simp [readPhase,setPhase,Literal.eval,Ne.symm a,Ne.symm b,Ne.symm c,sign]

def sameRow (left right : Clause Nat) : Bool := left.all right.contains && right.all left.contains

theorem sameRow_eval {left right : Clause Nat} (same : sameRow left right = true) (a : Nat → Bool) :
    Clause.eval a left = Clause.eval a right := by
  have cond := (show (left.all right.contains = true) ∧ (right.all left.contains = true) from by
    simpa only [sameRow,Bool.and_eq_true] using same)
  have equivalent (l : Literal Nat) : l ∈ left ↔ l ∈ right :=
    ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp cond.1 l h),
      fun h => List.contains_iff_mem.mp (List.all_eq_true.mp cond.2 l h)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,equivalent]

theorem anchor_eval (k : Anchor) (a : Nat → Bool) :
    Clause.eval a (headRow k) = ((readPhase k a).1 || (readPhase k a).2.1 || (readPhase k a).2.2) := by
  simp [headRow,readPhase,Clause.eval_cons,Bool.or_assoc]

theorem opposite_eval (k : Anchor) (a : Nat → Bool) :
    Clause.eval a ((headRow k).map flip) = (!(readPhase k a).1 || !(readPhase k a).2.1 || !(readPhase k a).2.2) := by
  have invert (l : Literal Nat) : (flip l).eval a = !l.eval a := by
    obtain ⟨v,s⟩ := l
    cases h : a v <;> cases s <;> simp [Literal.eval,flip,h]
  simp [headRow,readPhase,Clause.eval_cons,Bool.or_assoc,invert]

def getLit (r : Clause Nat) (n : Nat) : Literal Nat := (r[n]?).getD (0,false)

def readLink (k : Anchor) (r : Clause Nat) : Link :=
  let inside := innerLits k r
  (getLit (outerLits k r) 0,(normalize k (getLit inside 0),normalize k (getLit inside 1)))

def linkOK (k : Anchor) (r : Clause Nat) : Bool :=
  let inside := innerLits k r
  let link := readLink k r
  (inside.length == 2) && ((outerLits k r).length == 1) && (link.2.1.1 != link.2.2.1)

theorem readLink_valid {k : Anchor} {r : Clause Nat} (good : linkOK k r = true) : valid (readLink k r).2 := by
  have diff : (readLink k r).2.1.1 ≠ (readLink k r).2.2.1 := by simp only [linkOK,Bool.and_eq_true,bne_iff_ne] at good; exact good.2
  exact ⟨normalize_bound ..,normalize_bound ..,diff⟩

private theorem link_shape {k : Anchor} {r : Clause Nat} (good : linkOK k r = true) :
    ∃ x y z, innerLits k r = [x,y] ∧ outerLits k r = [z] := by
  simp only [linkOK,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨inside,outer⟩ := good.1
  generalize h : innerLits k r = xs at inside
  generalize j : outerLits k r = ys at outer
  rcases xs with _ | ⟨u,_ | ⟨v,_ | ⟨other,rest⟩⟩⟩ <;> simp at inside
  rcases ys with _ | ⟨w,_ | ⟨other,rest⟩⟩ <;> simp at outer
  exact ⟨u,v,w,rfl,rfl⟩

theorem readLink_exterior {k : Anchor} {r : Clause Nat} (good : linkOK k r = true) :
    privateName k (readLink k r).1.1 = false := by
  obtain ⟨x,y,z,_,out⟩ := link_shape good
  have present : z ∈ outerLits k r := by simp [out]
  have no := (List.mem_filter.mp present).2
  simpa [readLink,out,getLit] using no

theorem readLink_eval {k : Anchor} {r : Clause Nat} (good : linkOK k r = true) (a : Nat → Bool) :
    Clause.eval a r = ((readLink k r).1.eval a || pass (readPhase k a) (readLink k r).2) := by
  obtain ⟨x,y,z,inside,outside⟩ := link_shape good
  have rx : x ∈ innerLits k r := by simp [inside]
  have ry : y ∈ innerLits k r := by simp [inside]
  have rz : z ∈ outerLits k r := by simp [outside]
  have toX := List.mem_filter.mp rx
  have toY := List.mem_filter.mp ry
  have toZ := List.mem_filter.mp rz
  have support (l : Literal Nat) : l ∈ r ↔ l = z ∨ l = x ∨ l = y := by
    constructor
    · intro old
      cases h : privateName k l.1
      · have was : l ∈ outerLits k r := List.mem_filter.mpr ⟨old,by simp [h]⟩
        exact Or.inl (by simpa [outside] using was)
      · have was : l ∈ innerLits k r := List.mem_filter.mpr ⟨old,h⟩
        exact Or.inr (by simpa [inside] using was)
    · rintro (rfl | rfl | rfl)
      · exact toZ.1
      · exact toX.1
      · exact toY.1
  simp only [readLink,inside,outside,getLit,pass]
  change Clause.eval a r = (z.eval a || ((atPhase (readPhase k a) (normalize k x).1 == (normalize k x).2) ||
    (atPhase (readPhase k a) (normalize k y).1 == (normalize k y).2)))
  rw [normal_eval k a x toX.2,normal_eval k a y toY.2]
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,support,Bool.or_eq_true,Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨l,rfl | rfl | rfl,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨z,Or.inl rfl,h⟩
    · exact ⟨x,Or.inr (Or.inl rfl),h⟩
    · exact ⟨y,Or.inr (Or.inr rfl),h⟩

end CanonicalResidual.ComplementaryTriple

#print axioms CanonicalResidual.ComplementaryTriple.readLink_eval
