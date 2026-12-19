import CslibFrontier.Computability.Complexity.Problems.XORSAT

/-! Retain Gaussian pivots so that arbitrary free choices and queries can reuse them. -/
namespace CanonicalResidual.AffineSharedElimination

open Cslib.Complexity
open XORSAT.Dense (Row System Width Holds dot encRow)

abbrev Tape := List (Option Row)

def pivot (f : System) : Option Row := f.find? fun r => r.coeffs.headD false

def scan : Nat → System → Tape × Bool
  | 0, f => ([],f.all fun r => !r.rhs)
  | n+1, f =>
    let rest := scan n (XORSAT.Dense.step f)
    (pivot f :: rest.1, rest.2)

def expand (p : Option Row) (free : Bool) (tail : List Bool) : List Bool :=
  (p.elim free (fun r => r.rhs + dot r.coeffs.tail tail)) :: tail

def lift : Tape → List Bool → List Bool
  | p::t, b::bits => expand p b (lift t bits)
  | _, _ => []

def dropHead (r : Row) : Row := ⟨r.coeffs.tail,r.rhs⟩

def replay : Tape → Row → Row
  | [], q => ⟨[],q.rhs⟩
  | p::ps, q =>
    let tail := replay ps (p.elim (dropHead q) (fun r => XORSAT.Dense.clear r q))
    ⟨(p.isNone && q.coeffs.headD false)::tail.coeffs,tail.rhs⟩

def residual (r : Row) (a : List Bool) : Bool := dot r.coeffs a + r.rhs

private theorem dot_cons (r : Row) (b : Bool) (a : List Bool) :
    dot r.coeffs (b::a) = r.coeffs.headD false * b + dot r.coeffs.tail a := by
  cases r.coeffs <;> rfl

private theorem xor_self (b : Bool) : b + b = false := by cases b <;> rfl

private theorem pivot_head {f : System} {r : Row} (h : pivot f = some r) :
    r.coeffs.headD false = true := List.find?_some (p := fun r : Row => r.coeffs.headD false) h

private theorem pivot_member {f : System} {r : Row} (h : pivot f = some r) : r ∈ f :=
  List.mem_of_find?_eq_some h

private theorem zero_head {f : System} (h : pivot f = none) {r : Row} (used : r ∈ f) :
    r.coeffs.headD false = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h r used)

private theorem expand_holds (p : Row) (a : List Bool) (head : p.coeffs.headD false = true) :
    dot p.coeffs (expand (some p) false a) = p.rhs := by
  change dot p.coeffs ((p.rhs + dot p.coeffs.tail a)::a) = p.rhs
  rw [dot_cons,head]
  change p.rhs + dot p.coeffs.tail a + dot p.coeffs.tail a = p.rhs
  rw [add_assoc,xor_self,show false = (0 : Bool) from rfl,add_zero]

private theorem expand_step {f : System} {n : Nat} (width : Width (n+1) f) (free : Bool) (a : List Bool) :
    Holds f (expand (pivot f) free a) ↔ Holds (XORSAT.Dense.step f) a := by
  cases h : pivot f with
  | none =>
    have step : XORSAT.Dense.step f = f.map dropHead := by
      unfold XORSAT.Dense.step
      change f.map (XORSAT.Dense.clear ((pivot f).getD ⟨[],false⟩)) = f.map dropHead
      apply List.map_congr_left
      intro r hr
      simp only [XORSAT.Dense.clear,zero_head h hr,Bool.false_eq_true,ite_false,dropHead]
    rw [step]
    constructor
    · rintro good _ used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      have yes := good r hr
      change dot r.coeffs (free::a) = r.rhs at yes
      rw [dot_cons,zero_head h hr] at yes
      simpa only [dropHead,show (false : Bool) = 0 from rfl,zero_mul,zero_add] using yes
    · intro good r hr
      change dot r.coeffs (free::a) = r.rhs
      rw [dot_cons,zero_head h hr]
      simpa only [dropHead,show (false : Bool) = 0 from rfl,zero_mul,zero_add]
        using good (dropHead r) (List.mem_map_of_mem hr)
  | some p =>
    have step : XORSAT.Dense.step f = f.map (XORSAT.Dense.clear p) := by
      unfold XORSAT.Dense.step
      change f.map (XORSAT.Dense.clear ((pivot f).getD ⟨[],false⟩)) = _
      rw [h]
      rfl
    rw [step]
    have hp := pivot_head h
    let b := p.rhs + dot p.coeffs.tail a
    have valid : dot p.coeffs (b::a) = p.rhs := expand_holds p a hp
    constructor
    · rintro good _ used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      exact (XORSAT.Dense.clear_holds_iff p r ((width r hr).trans (width p (pivot_member h)).symm)
        b a hp valid).mpr (good r hr)
    · intro good r hr
      exact (XORSAT.Dense.clear_holds_iff p r ((width r hr).trans (width p (pivot_member h)).symm)
        b a hp valid).mp (good _ (List.mem_map_of_mem hr))

private theorem expand_recovers {f : System} {b : Bool} {a : List Bool}
    (model : Holds f (b::a)) : expand (pivot f) b a = b::a := by
  cases h : pivot f with
  | none => rfl
  | some p =>
    have yes := model p (pivot_member h)
    rw [dot_cons,pivot_head h] at yes
    change b + dot p.coeffs.tail a = p.rhs at yes
    have recover : p.rhs + dot p.coeffs.tail a = b := by
      rw [← yes,add_assoc,xor_self,show false = (0 : Bool) from rfl,add_zero]
    simp [expand,recover]

theorem tape_length (n : Nat) (f : System) : (scan n f).1.length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [scan, ih]

theorem lift_length {t : Tape} {a : List Bool} (length : a.length = t.length) :
    (lift t a).length = t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons p ps ih =>
    cases a with
    | nil => simp at length
    | cons b bs => simpa [lift,expand] using ih (Nat.add_right_cancel length)

theorem scan_lift_iff {n : Nat} {f : System} (width : Width n f) {seed : List Bool}
    (size : seed.length = n) :
    Holds f (lift (scan n f).1 seed) ↔ (scan n f).2 = true := by
  induction n generalizing f seed with
  | zero =>
    have empty : seed = [] := List.length_eq_zero_iff.mp size
    subst seed
    simp only [scan,lift,List.all_eq_true,Bool.not_eq_true',Holds]
    constructor
    · intro good r hr
      have emptyCoeff := List.length_eq_zero_iff.mp (width r hr)
      exact (show false = r.rhs by simpa only [emptyCoeff,dot] using good r hr).symm
    · intro good r hr
      have emptyCoeff := List.length_eq_zero_iff.mp (width r hr)
      rw [emptyCoeff]
      exact (good r hr).symm
  | succ n ih =>
    cases seed with
    | nil => simp at size
    | cons b tail =>
      change Holds f (expand (pivot f) b (lift (scan n (XORSAT.Dense.step f)).1 tail)) ↔ _
      rw [expand_step width]
      exact ih (XORSAT.Dense.width_step width) (Nat.add_right_cancel size)

theorem scan_recovers {n : Nat} {f : System} (width : Width n f) {a : List Bool} (size : a.length = n)
    (model : Holds f a) : lift (scan n f).1 a = a := by
  induction n generalizing f a with
  | zero =>
    have empty : a = [] := List.length_eq_zero_iff.mp size
    subst a
    rfl
  | succ n ih =>
    cases a with
    | nil => simp at size
    | cons b tail =>
      have same := expand_recovers model
      have child := (expand_step width b tail).mp (same.symm ▸ model)
      change expand (pivot f) b (lift (scan n (XORSAT.Dense.step f)).1 tail) = b::tail
      rw [ih (XORSAT.Dense.width_step width) (Nat.add_right_cancel size) child, same]

theorem scan_decides {n : Nat} {f : System} (width : Width n f) :
    (scan n f).2 = true ↔ XORSAT.Dense.Satisfiable n f := by
  constructor
  · intro live
    let seed := List.replicate n false
    have size : seed.length = n := List.length_replicate
    exact ⟨_,(lift_length (size.trans (tape_length n f).symm)).trans (tape_length n f),
      (scan_lift_iff width size).mpr live⟩
  · rintro ⟨a,size,model⟩
    exact (scan_lift_iff width size).mp (by simpa only [scan_recovers width size model] using model)

end CanonicalResidual.AffineSharedElimination
