import ResidualTernaryMixedRelation

/-! Exact summaries of three-port tables using at most two private names. -/
namespace CanonicalResidual.TernaryMixedRelation.Lift

open Cslib.Logic.PL
open TernaryMixedRelation (Point Table points parity toggle block)

abbrev Slot := Fin 5
abbrev Template := AffineSystem Slot × CNF Slot
abbrev Mask := (Point × Point) × (Bool × Bool)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def mask (t : Table) : Mask :=
  (((t.contains (false,false,false),t.contains (false,false,true),t.contains (false,true,false)),
    (t.contains (false,true,true),t.contains (true,false,false),t.contains (true,false,true))),
    (t.contains (true,true,false),t.contains (true,true,true)))

def allowed (m : Mask) : Point → Bool
  | (false,false,false) => m.1.1.1
  | (false,false,true) => m.1.1.2.1
  | (false,true,false) => m.1.1.2.2
  | (false,true,true) => m.1.2.1
  | (true,false,false) => m.1.2.2.1
  | (true,false,true) => m.1.2.2.2
  | (true,true,false) => m.2.1
  | (true,true,true) => m.2.2

theorem allowed_mask (t : Table) (p : Point) : allowed (mask t) p = t.contains p := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def opposite (p : Point) : Point := (!p.1,!p.2.1,!p.2.2)

def assignment (p : Point) (a b : Bool) (i : Slot) : Bool :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else if i = 2 then p.2.2 else if i = 3 then a else b

def avoids (p q : Point) : Bool := q != p && q != opposite p

def slot (i : Fin 3) : Slot := ⟨i.val,by omega⟩

def oldClause (c : Clause (Fin 3)) : Clause Slot := c.map fun l => (slot l.1,l.2)

def parityPatch (p q : Point) : Clause Slot :=
  if parity p == parity q then
    let i : Fin 3 := if p.1 == q.1 then 0 else if p.2.1 == q.2.1 then 1 else 2
    [(3,!parity p),(slot i,!TernaryMixedRelation.reads p i)]
  else
    let i : Fin 3 := if p.1 != q.1 then 0 else if p.2.1 != q.2.1 then 1 else 2
    oldClause (block p i)

def patch (missing : List Point) (p : Point) : Clause Slot :=
  parityPatch p ((missing.find? (avoids p)).getD p)

def singleton (p : Point) : Template :=
  ([⟨[0,3,4],!p.1⟩], [[(3,false),(1,!p.2.1)],[(4,false),(2,!p.2.2)]])

def antipodes (p : Point) : Template :=
  ([⟨[0,1,3],p.1 ^^ p.2.1⟩,⟨[1,2,4],p.2.1 ^^ p.2.2⟩], [[(3,true),(4,true)]])

def sharedParity (missing : List Point) : Template :=
  ([⟨[0,1,2,3],false⟩], missing.map (patch missing))

def fallback (m : Mask) : Nat × Template :=
  let missing := points.filter fun p => !(allowed m p)
  match missing with
  | [] => (0,([],[]))
  | [p] => (2,singleton p)
  | [p,q] => if q == opposite p then (2,antipodes p) else (1,sharedParity missing)
  | _ => (1,sharedParity missing)

def test (f : Template) (a : Slot → Bool) : Bool :=
  (f.1.all fun e => (e.vars.map a).sum == e.rhs) && f.2.eval a

theorem test_exact (f : Template) (a : Slot → Bool) :
    test f a = true ↔ f.1.Holds a ∧ f.2.eval a = true := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,AffineSystem.Holds,AffineEquation.Holds]

def projected (f : Template) (p : Point) : Bool :=
  test f (assignment p false false) || test f (assignment p false true) ||
    test f (assignment p true false) || test f (assignment p true true)

theorem projected_exact (f : Template) (p : Point) : projected f p = true ↔
    ∃ a b, f.1.Holds (assignment p a b) ∧ f.2.eval (assignment p a b) = true := by
  simp only [projected,Bool.or_eq_true,test_exact]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨false,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨true,true,h⟩
  · rintro ⟨a,b,h⟩
    cases a <;> cases b
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

private theorem fallback_check : ∀ m : Mask, ∀ p : Point, projected (fallback m).2 p = allowed m p := by
  decide +kernel

theorem fallback_exact (t : Table) (p : Point) :
    t.contains p = true ↔ ∃ a b, ((fallback (mask t)).2).1.Holds (assignment p a b) ∧
        ((fallback (mask t)).2).2.eval (assignment p a b) = true := by
  rw [← allowed_mask, ← fallback_check, projected_exact]

def slotsFit (n : Nat) (f : Template) : Bool :=
  (f.1.all fun e => e.vars.all fun i => i.val < 3+n) &&
    (f.2.all fun r => r.length ≤ 2 && (r.all fun l => l.1.val < 3+n))

private theorem fallback_shape_check : ∀ m : Mask,
    (fallback m).1 ≤ 2 ∧ slotsFit (fallback m).1 (fallback m).2 = true := by
  decide +kernel

theorem fallback_shape (m : Mask) :
    (fallback m).1 ≤ 2 ∧
    (∀ e ∈ (fallback m).2.1, ∀ i ∈ e.vars, i.val < 3 + (fallback m).1) ∧
    (∀ r ∈ (fallback m).2.2, r.length ≤ 2 ∧ ∀ l ∈ r, l.1.val < 3 + (fallback m).1) := by
  have h := fallback_shape_check m
  simpa only [slotsFit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using h

#print axioms fallback_exact
#print axioms fallback_shape

end CanonicalResidual.TernaryMixedRelation.Lift
