import ResidualSameScopePairBoundarySolve
import ResidualAffineWidthTwo

/-! Quotient two complement-invariant ternary tables by simultaneous
complement. On each side, the allowed hidden phases depend on one parity. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Eqn Equations)

set_option maxRecDepth 10500
set_option maxHeartbeats 3200000

abbrev Port := Nat × Nat
abbrev Ports := Port × Port
abbrev Frame := Nat × Ports
abbrev Flags := Bool × Bool
abbrev Mask := Flags × Flags
abbrev Summary := Equations × Equations
abbrev Block := Frame × Pair
abbrev Input := Block × Equations

def flag (flags : Flags) (v : Bool) : Bool := if v then flags.2 else flags.1

def allows (m : Mask) (hidden parity : Bool) : Bool :=
  flag (if parity then m.2 else m.1) hidden

def domain (m : Mask) (p : Bool) : Bool := allows m false p || allows m true p

def single (m : Mask) (p : Bool) : Bool := allows m false p ^^ allows m true p

def selected (m : Mask) (p : Bool) : Bool := allows m true p

def slope (m : Mask) : Bool := selected m false ^^ selected m true

def joins (l r : Mask) (p q cross : Bool) : Bool :=
  (allows l false p && allows r cross q) || (allows l true p && allows r (!cross) q)

private theorem flags_join :
    ∀ l0 l1 r0 r1 cross : Bool,
      ((l0 && (if cross then r1 else r0)) || (l1 && (if cross then r0 else r1))) =
      ((l0 || l1) && (r0 || r1) && !((l0 ^^ l1) && (r0 ^^ r1) && (cross ^^ (l1 ^^ r1)))) := by
  decide

theorem joins_exact (l r : Mask) (p q cross : Bool) :
    joins l r p q cross = (domain l p && domain r q &&
      !(single l p && single r q && (cross ^^ (selected l p ^^ selected r q)))) := by
  cases cross
  · exact flags_join (allows l false p) (allows l true p) (allows r false q) (allows r true q) false
  · exact flags_join (allows l false p) (allows l true p) (allows r false q) (allows r true q) true

theorem selected_affine (m : Mask) (p : Bool) :
    selected m p = (selected m false ^^ (slope m && p)) := by
  have same : ∀ x y v : Bool, (if v then y else x) = (x ^^ ((x ^^ y) && v)) := by decide
  cases p
  · exact same (selected m false) (selected m true) false
  · exact same (selected m false) (selected m true) true

def portParity (p : Port) (a : Nat → Bool) : Bool := a p.1 ^^ a p.2

def unary (p : Port) (f : Flags) : Eqn :=
  if f.1 == f.2 then ⟨[],!f.1⟩ else ⟨[p.1,p.2],f.2⟩

def support (p : Port) (coefficient : Bool) : Names :=
  if coefficient then [p.1,p.2] else []

def wrong (ports : Ports) (l r : Mask) : Eqn :=
  ⟨[ports.1.1,ports.2.1] ++ (support ports.1 (slope l) ++ support ports.2 (slope r)),
    !(selected l false ^^ selected r false)⟩

def compile (ports : Ports) (l r : Mask) : Summary :=
  ([unary ports.1 (domain l false,domain l true),unary ports.2 (domain r false,domain r true)],
   [unary ports.1 (single l false,single l true),unary ports.2 (single r false,single r true),wrong ports l r])

def Models (s : Summary) (a : Nat → Bool) : Prop := s.1.Holds a ∧ ¬ s.2.Holds a

theorem unary_exact (p : Port) (f : Flags) (a : Nat → Bool) :
    (unary p f).Holds a ↔ flag f (portParity p a) = true := by
  rcases f with ⟨f0,f1⟩
  cases f0 <;> cases f1 <;> cases h : a p.1 <;> cases j : a p.2 <;>
    simp [unary,flag,portParity,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,h,j]

private theorem support_sum (p : Port) (c : Bool) (a : Nat → Bool) :
    ((support p c).map a).sum = (c && portParity p a) := by
  cases c <;> simp [support,portParity,Bool.add_eq_xor,Bool.zero_eq_false]

private theorem wrong_bit :
    ∀ c p q u v : Bool, (c ^^ (p ^^ q)) = !(u ^^ v) ↔ (c ^^ ((u ^^ p) ^^ (v ^^ q))) = true := by
  decide

theorem wrong_exact (ports : Ports) (l r : Mask) (a : Nat → Bool) :
    (wrong ports l r).Holds a ↔
      (portParity (ports.1.1,ports.2.1) a ^^
        (selected l (portParity ports.1 a) ^^ selected r (portParity ports.2 a))) = true := by
  rw [selected_affine l (portParity ports.1 a),selected_affine r (portParity ports.2 a)]
  simp only [wrong,AffineEquation.Holds,List.map_append,List.sum_append,support_sum,portParity,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor]
  apply wrong_bit

private theorem flag_of_two (g : Bool → Bool) (v : Bool) : flag (g false,g true) v = g v := by
  cases v <;> rfl

theorem compile_exact (ports : Ports) (l r : Mask) (a : Nat → Bool) :
    Models (compile ports l r) a ↔
      joins l r (portParity ports.1 a) (portParity ports.2 a) (portParity (ports.1.1,ports.2.1) a) = true := by
  rw [joins_exact]
  simp only [Models,compile,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,unary_exact,flag_of_two,wrong_exact,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff]
  simp only [ne_eq,Bool.and_eq_true,and_assoc]

def seen (t : Table) (x : Nat) (p : Port) (s a b : Bool) : Bool :=
  t.2.any fun w =>
    (value t.1 w x == s) && (value t.1 w p.1 == a) && (value t.1 w p.2 == b)

def mask (t : Table) (x : Nat) (p : Port) : Mask :=
  ((seen t x p false false false,seen t x p false true true),
   (seen t x p false false true,seen t x p false true false))

def symmetric (t : Table) (x : Nat) (p : Port) : Bool :=
  seen t x p true false false == seen t x p false true true &&
  seen t x p true false true == seen t x p false true false &&
  seen t x p true true false == seen t x p false false true &&
  seen t x p true true true == seen t x p false false false

theorem seen_exact {t : Table} {x : Nat} {p : Port} (scope : t.1 = [x,p.1,p.2]) (a : Nat → Bool) :
    seen t x p (a x) (a p.1) (a p.2) = true ↔ Fits t a := by
  simp only [seen,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Fits,Agrees,scope,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,and_assoc]

theorem seen_symmetric_exact {t : Table} {x : Nat} {p : Port} (checked : symmetric t x p = true)
    (s a b : Bool) : seen t x p s a b = allows (mask t x p) (s ^^ a) (a ^^ b) := by
  simp only [symmetric,Bool.and_eq_true,beq_iff_eq] at checked
  cases s <;> cases a <;> cases b <;> simp_all [allows,mask,flag]

def patch (x : Nat) (a : Nat → Bool) (b : Bool) : Nat → Bool :=
  fun v => if v = x then b else a v

def extract (b : Block) : Option Summary :=
  let x := b.1.1
  let ports := b.1.2
  let l := b.2.1
  let r := b.2.2
  if ([ports.1.1,ports.1.2,ports.2.1,ports.2.2].contains x) then none else
  if (l.1 == [x,ports.1.1,ports.1.2]) && (r.1 == [x,ports.2.1,ports.2.2]) &&
      symmetric l x ports.1 && symmetric r x ports.2 then
    some (compile ports (mask l x ports.1) (mask r x ports.2))
  else none

private theorem joined_exists (l r : Mask) (p q c : Bool) :
    joins l r p q c = true ↔ ∃ h : Bool,allows l h p = true ∧ allows r (h ^^ c) q = true := by
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨false,h.1,by simpa using h.2⟩
    · exact ⟨true,h.1,by simpa using h.2⟩
  · rintro ⟨h,left,right⟩
    cases h
    · exact Or.inl ⟨left,by simpa using right⟩
    · exact Or.inr ⟨left,by simpa using right⟩

theorem extract_exact {b : Block} {s : Summary} (found : extract b = some s) (a : Nat → Bool) :
    Models s a ↔ ∃ v : Bool,Fits b.2.1 (patch b.1.1 a v) ∧ Fits b.2.2 (patch b.1.1 a v) := by
  rcases b with ⟨⟨x,p,q⟩,l,r⟩
  simp only [extract] at found
  split at found
  · contradiction
  · rename_i fresh
    split at found
    · rename_i checks
      obtain ⟨⟨⟨scopeL,scopeR⟩,okL⟩,okR⟩ := show
        ((l.1 = [x,p.1,p.2] ∧ r.1 = [x,q.1,q.2]) ∧ symmetric l x p = true) ∧ symmetric r x q = true
        by simpa [Bool.and_eq_true] using checks
      have different : p.1 ≠ x ∧ p.2 ≠ x ∧ q.1 ≠ x ∧ q.2 ≠ x := by
        have h : x ≠ p.1 ∧ x ≠ p.2 ∧ x ≠ q.1 ∧ x ≠ q.2 := by simpa [not_or] using fresh
        exact ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
      have agree (m : Table) (u : Port) (ok : symmetric m x u = true)
          (scope : m.1 = [x,u.1,u.2]) (left : u.1 ≠ x) (right : u.2 ≠ x) (v : Bool) :
          Fits m (patch x a v) ↔ allows (mask m x u) (v ^^ a u.1) (portParity u a) = true := by
        rw [← seen_exact scope,seen_symmetric_exact ok]
        simp [patch,left,right,portParity]
      have pairXor (v : Bool) : ((v ^^ a p.1) ^^ (a p.1 ^^ a q.1)) = (v ^^ a q.1) := by
        cases v <;> cases a p.1 <;> cases a q.1 <;> decide
      have undo (v : Bool) : ((v ^^ a p.1) ^^ a p.1) = v := by
        cases v <;> cases a p.1 <;> decide
      rw [← Option.some.inj found,compile_exact,joined_exists]
      simp only [agree l p okL scopeL different.1 different.2.1,
        agree r q okR scopeR different.2.2.1 different.2.2.2]
      constructor
      · rintro ⟨h,hl,hr⟩
        refine ⟨h ^^ a p.1,by simpa [undo] using hl,?_⟩
        simpa only [portParity,Bool.xor_assoc] using hr
      · rintro ⟨v,vl,vr⟩
        exact ⟨v ^^ a p.1,vl,by simpa only [portParity,pairXor] using vr⟩
    · contradiction

theorem compile_size (ports : Ports) (l r : Mask) :
    (compile ports l r).1.length = 2 ∧ (compile ports l r).2.length = 3 := ⟨rfl,rfl⟩

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

