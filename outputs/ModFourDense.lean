import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Unit pivots modulo four, with even columns passed to the native dense
Boolean solver after division by two. The elimination follows the parked
column construction of ModNineDense. -/
namespace CanonicalResidual.ModFourDense

open Cslib.Complexity

abbrev E := ZMod 4
abbrev F := Bool

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def residue (x : E) : F := x.val % 2 == 1
def digit (x : E) : F := x.val / 2 == 1
def embed (x : F) : E := if x then 1 else 0
def twice (x : F) : E := 2 * embed x
def unit (x : E) : Bool := residue x

theorem residue_embed (x : F) : residue (embed x) = x := by cases x <;> decide

private theorem twice_injective : Function.Injective twice := by
  have all : ∀ a b : F,twice a = twice b → a = b := by decide +kernel
  intro a b h
  exact all a b h

private theorem twice_digit (x : E) (hx : unit x = false) : twice (digit x) = x := by
  have all : ∀ x : E,unit x = false → twice (digit x) = x := by decide +kernel
  exact all x hx

private theorem twice_add : ∀ x y : F,twice (x+y) = twice x + twice y := by decide +kernel
private theorem twice_mul : ∀ (x : F) (y : E),twice (x*residue y) = twice x*y := by decide +kernel
private theorem mul_unit_iff : ∀ a : E,unit a = true → ∀ b : E,a*b = 0 ↔ b = 0 := by decide +kernel
private theorem mul_cancelPivot : ∀ a : E,unit a = true → ∀ b : E,a*(a*b) = b := by decide +kernel
private theorem closed : ∀ x y a b : E,unit x = false → unit y = false →
    unit (a*x-b*y) = false := by decide +kernel

structure Row where
  front : List E
  back : List E
  rhs : E
  deriving DecidableEq

structure State where
  parked : Nat
  rows : List Row
  deriving DecidableEq

structure Input where
  width : Nat
  rows : List Row
  deriving DecidableEq

def dot : List E → List E → E
  | x::xs,y::ys => x*y + dot xs ys
  | _,_ => 0

def value (r : Row) (f b : List E) : E := dot r.front f + dot r.back b
def lead (r : Row) : E := r.front.headD 0

def Width (n : Nat) (s : State) : Prop :=
  ∀ r ∈ s.rows,r.front.length = n ∧ r.back.length = s.parked

def Parked (s : State) : Prop := ∀ r ∈ s.rows,∀ x ∈ r.back,unit x = false

def Models (s : State) (xs ys : List E) : Prop :=
  ∀ r ∈ s.rows,value r xs ys = r.rhs

def Feasible (n : Nat) (s : State) : Prop :=
  ∃ f b : List E,f.length = n ∧ b.length = s.parked ∧ Models s f b

def mix (a b : E) (p : E × E) : E := a*p.1-b*p.2

def blend (a b : E) (xs ys : List E) : List E := (xs.zip ys).map (mix a b)

def clear (p r : Row) : Row :=
  ⟨blend (lead p) (lead r) r.front.tail p.front.tail,
   blend (lead p) (lead r) r.back p.back,mix (lead p) (lead r) (r.rhs,p.rhs)⟩

def postpone (r : Row) : Row := ⟨r.front.tail,r.front.take 1 ++ r.back,r.rhs⟩

def pivot (s : State) : Option Row := s.rows.find? (unit ∘ lead)

def step (s : State) : State :=
  match pivot s with
  | none => ⟨s.parked+1,s.rows.map postpone⟩
  | some p => ⟨s.parked,s.rows.map (clear p)⟩

private theorem dot_head (xs : List E) (v : E) (tail : List E) :
    dot xs (v::tail) = xs.headD 0 * v + dot xs.tail tail := by
  cases xs <;> simp [dot]

private theorem dot_blend {xs ys : List E} (same : xs.length = ys.length) (a b : E) (v : List E) :
    dot (blend a b xs ys) v = a * dot xs v - b * dot ys v := by
  induction xs generalizing ys v with
  | nil => cases ys <;> simp_all [dot,blend]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      cases v with
      | nil => simp [dot]
      | cons c cs =>
        have sameTail : xs.length = ys.length := by simpa using same
        change mix a b (x,y)*c + dot (blend a b xs ys) cs =
          a*(x*c+dot xs cs) - b*(y*c+dot ys cs)
        rw [ih sameTail]
        simp only [mix]
        ring

private theorem nonempty_front {r : Row} {n : Nat} (len : r.front.length = n+1) :
    r.front ≠ [] := by
  intro empty
  simp [empty] at len

private theorem postpone_back (r : Row) (fresh : r.front ≠ []) :
    (postpone r).back = lead r :: r.back := by
  cases h : r.front <;> simp_all [postpone,lead]

private theorem postpone_exact (r : Row) (fresh : r.front ≠ []) (x : E) (a b : List E) :
    value (postpone r) a (x::b) = value r (x::a) b := by
  simp only [value,postpone_back r fresh,dot_head,lead,List.headD_cons,List.tail_cons]
  change dot r.front.tail a + (r.front.headD 0 * x + dot r.back b) =
    (r.front.headD 0 * x + dot r.front.tail a) + dot r.back b
  ring

private theorem clear_exact {p r : Row} (frontEq : r.front.length = p.front.length)
    (backEq : r.back.length = p.back.length) (unitPivot : unit (lead p) = true)
    (x : E) (a b : List E) (solved : value p (x::a) b = p.rhs) :
    value (clear p r) a b = (clear p r).rhs ↔ value r (x::a) b = r.rhs := by
  have tailEq : r.front.tail.length = p.front.tail.length := by simp [List.length_tail,frontEq]
  simp only [value,clear,dot_blend tailEq,dot_blend backEq,mix]
  rw [← sub_eq_zero (a := _ + _)]
  have keepPivot : lead p*x + dot p.front.tail a + dot p.back b = p.rhs := by
    simpa only [value,dot_head,lead] using solved
  have cancel :
      lead p * dot r.front.tail a - lead r * dot p.front.tail a +
        (lead p * dot r.back b - lead r * dot p.back b) -
          (lead p*r.rhs-lead r*p.rhs) =
      lead p*(lead r*x + dot r.front.tail a + dot r.back b - r.rhs) := by
    rw [← keepPivot]
    ring
  rw [cancel,(mul_unit_iff _ unitPivot _),sub_eq_zero,dot_head]
  rfl

theorem width_step {s : State} {n : Nat} (hw : Width (n+1) s) : Width n (step s) := by
  intro r hr
  cases choice : pivot s with
  | none =>
    simp only [step,choice] at hr ⊢
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simp [postpone,List.length_tail,List.length_take,(hw e he).1,(hw e he).2,Nat.add_comm]
  | some p =>
    simp only [step,choice] at hr ⊢
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hp := hw p (List.mem_of_find?_eq_some choice)
    simp [clear,blend,List.length_zip,List.length_tail,(hw e he).1,(hw e he).2,hp.1,hp.2]

private theorem blend_parked {xs ys : List E} (hx : ∀ x ∈ xs,unit x = false)
    (hy : ∀ y ∈ ys,unit y = false) (a b : E) : ∀ z ∈ blend a b xs ys,unit z = false := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  exact closed _ _ a b (hx _ (List.of_mem_zip hq).1) (hy _ (List.of_mem_zip hq).2)

theorem parked_step {s : State} (hb : Parked s) : Parked (step s) := by
  intro r hr
  cases choice : pivot s with
  | none =>
    simp only [step,choice] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    intro x hx
    rcases List.mem_append.mp hx with first | tail
    · have eq : x = lead e := by
        cases h : e.front <;> simp_all [lead]
      subst x
      have no := List.find?_eq_none.mp choice e he
      simpa [Function.comp_apply] using Bool.eq_false_iff.mpr no
    · exact hb e he x tail
  | some p =>
    simp only [step,choice] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact blend_parked (hb e he) (hb p (List.mem_of_find?_eq_some choice)) _ _

theorem step_exact {s : State} {n : Nat} (hw : Width (n+1) s) :
    Feasible n (step s) ↔ Feasible (n+1) s := by
  cases choice : pivot s with
  | none =>
    simp only [step,choice,Feasible,Models]
    constructor
    · rintro ⟨a,b,ha,hb,model⟩
      cases b with
      | nil => simp at hb
      | cons x b =>
        refine ⟨x::a,b,by simp [ha],by simpa using hb,?_⟩
        intro r hr
        rw [← postpone_exact r (nonempty_front (hw r hr).1)]
        exact model _ (List.mem_map_of_mem hr)
    · rintro ⟨a,b,ha,hb,model⟩
      cases a with
      | nil => simp at ha
      | cons x a =>
        refine ⟨a,x::b,by simpa using ha,by simp [hb],?_⟩
        intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        rw [postpone_exact e (nonempty_front (hw e he).1)]
        exact model _ he
  | some p =>
    have used := List.mem_of_find?_eq_some choice
    have unitPivot : unit (lead p) = true := List.find?_some (p := unit ∘ lead) choice
    have clearLaw (r : Row) (hr : r ∈ s.rows) (x : E) (a b : List E)
        (solved : value p (x::a) b = p.rhs) :=
      clear_exact ((hw r hr).1.trans (hw p used).1.symm)
        ((hw r hr).2.trans (hw p used).2.symm) unitPivot x a b solved
    simp only [step,choice,Feasible,Models]
    constructor
    · rintro ⟨a,b,ha,hb,model⟩
      let x := lead p * (p.rhs - (dot p.front.tail a + dot p.back b))
      have solved : value p (x::a) b = p.rhs := by
        rw [value,dot_head]
        change lead p * x + dot p.front.tail a + dot p.back b = p.rhs
        dsimp only [x]
        rw [mul_cancelPivot _ unitPivot]
        ring
      refine ⟨x::a,b,by simp [ha],hb,?_⟩
      intro r hr
      exact (clearLaw r hr x a b solved).mp (model _ (List.mem_map_of_mem hr))
    · rintro ⟨a,b,ha,hb,model⟩
      cases a with
      | nil => simp at ha
      | cons x a =>
        refine ⟨a,b,by simpa using ha,hb,?_⟩
        intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        exact (clearLaw e he x a b (model _ used)).mpr (model _ he)

theorem elimination {n : Nat} {s : State} (hw : Width n s) (hb : Parked s) :
    Width 0 (step^[n] s) ∧ Parked (step^[n] s) ∧
      (Feasible 0 (step^[n] s) ↔ Feasible n s) := by
  induction n generalizing s with
  | zero => exact ⟨hw,hb,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨width,parked,eq⟩ := ih (width_step hw) (parked_step hb)
    exact ⟨width,parked,eq.trans (step_exact hw)⟩

def divide (s : State) : XORSAT.Dense.Input :=
  ⟨s.parked,s.rows.map fun r => ⟨r.back.map digit,digit r.rhs⟩⟩

def finish (s : State) : Bool :=
  (s.rows.all fun r => !unit r.rhs) && XORSAT.Dense.decide (divide s)

private theorem dot_digits {xs : List E} (hx : ∀ x ∈ xs,unit x = false) (a : List E) :
    twice (XORSAT.Dense.dot (xs.map digit) (a.map residue)) = dot xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,XORSAT.Dense.dot,twice_add,twice_mul,twice_digit x (hx x (by simp)),dot,
        ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))]

theorem finish_exact {s : State} (hw : Width 0 s) (hb : Parked s) :
    finish s = true ↔ Feasible 0 s := by
  have divideWidth : XORSAT.Dense.Width s.parked (divide s).rows := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact (List.length_map _).trans (hw q hq).2
  have law (r : Row) (hr : r ∈ s.rows) (a : List E) :
      value r [] a = twice (XORSAT.Dense.dot (r.back.map digit) (a.map residue)) := by
    rw [dot_digits (hb r hr)]
    simp [value,List.eq_nil_of_length_eq_zero (hw r hr).1,dot]
  have neg_eq : ∀ b : Bool, (!b) = true ↔ b = false := by decide +kernel
  simp only [finish,Bool.and_eq_true,List.all_eq_true,neg_eq,XORSAT.Dense.decide_eq_true_iff]
  change ((∀ r ∈ s.rows,unit r.rhs = false) ∧
    XORSAT.Dense.Width s.parked (divide s).rows ∧ XORSAT.Dense.Satisfiable s.parked (divide s).rows) ↔ _
  constructor
  · rintro ⟨rhs,_,a,ha,model⟩
    let lifted := a.map embed
    have residues : lifted.map residue = a := by simp [lifted,List.map_map,Function.comp_def,residue_embed]
    refine ⟨[],lifted,rfl,by simp [lifted,ha],?_⟩
    intro r hr
    rw [law r hr,residues,← twice_digit r.rhs (rhs r hr)]
    apply congrArg twice
    exact model ⟨r.back.map digit,digit r.rhs⟩ (List.mem_map_of_mem hr)
  · rintro ⟨a,b,ha,hbLen,model⟩
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    have rhs : ∀ r ∈ s.rows,unit r.rhs = false := by
      intro r hr
      rw [← model r hr,law r hr]
      have all : ∀ x : F,unit (twice x) = false := by decide +kernel
      exact all _
    refine ⟨rhs,divideWidth,b.map residue,by simp [hbLen],?_⟩
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply twice_injective
    rw [twice_digit _ (rhs q hq),← law q hq]
    exact model q hq

def start (q : Input) : State := ⟨0,q.rows⟩

def decide (q : Input) : Bool := finish (step^[q.width] (start q))

theorem decide_exact (q : Input) (hw : Width q.width (start q)) :
    decide q = true ↔ Feasible q.width (start q) := by
  have hb : Parked (start q) := by
    intro r hr x hx
    have := List.eq_nil_of_length_eq_zero (hw r hr).2
    simp [this] at hx
  obtain ⟨width,parked,eq⟩ := elimination hw hb
  exact (finish_exact width parked).trans eq


#print axioms step_exact
#print axioms elimination
#print axioms decide_exact

end CanonicalResidual.ModFourDense


