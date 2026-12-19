import ModThreeDense
import Mathlib.Tactic.LinearCombination

/-! Unit pivots over Z/9 clear a column. A column containing only multiples of
three is postponed and passed to the existing F₃ solver after division by three. -/
namespace CanonicalResidual.ModNineDense

abbrev E := ZMod 9
abbrev F := ModThreeDense.F

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def residue (x : E) : F := x.val
def digit (x : E) : F := (x.val / 3 : Nat)
def embed (x : F) : E := x.val
def three (x : F) : E := 3 * embed x
def unit (x : E) : Bool := residue x != 0

theorem residue_embed (x : F) : residue (embed x) = x := by
  have all : ∀ x : F,residue (embed x) = x := by decide +kernel
  exact all x

private theorem three_injective : Function.Injective three := by
  have all : ∀ a b : F,three a = three b → a = b := by decide +kernel
  intro a b h
  exact all a b h

private theorem three_digit (x : E) (hx : unit x = false) : three (digit x) = x := by
  have zero : residue x = 0 := by simpa [unit] using hx
  have rem : x.val % 3 = 0 := by
    have eq := congrArg (fun z : F => z.val) zero
    change ((x.val : F).val) = (0 : F).val at eq
    rw [ZMod.val_natCast] at eq
    exact eq
  have lt := ZMod.val_lt x
  have quot : x.val / 3 < 3 := by omega
  have represented : (digit x).val = x.val / 3 := by
    simp [digit,ZMod.val_natCast,Nat.mod_eq_of_lt quot]
  have multiple : 3 * (digit x).val = x.val := by rw [represented]; omega
  calc
    three (digit x) = ((3 * (digit x).val : Nat) : E) := by simp [three,embed]
    _ = x := by rw [multiple,ZMod.natCast_zmod_val]

private theorem three_add : ∀ x y : F,three (x+y) = three x + three y := by decide +kernel
private theorem three_mul : ∀ (x : F) (y : E),three (x*residue y) = three x*y := by decide +kernel
private theorem mul_unit_iff : ∀ a : E, unit a = true → ∀ b : E,a*b = 0 ↔ b = 0 := by decide +kernel
private theorem mul_cancelPivot : ∀ a : E, unit a = true → ∀ b : E,a*(a^5*b) = b := by decide +kernel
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
      let x := (lead p)^5 * (p.rhs - (dot p.front.tail a + dot p.back b))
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

def divide (s : State) : ModThreeDense.Input :=
  ⟨s.parked,s.rows.map fun r => ⟨r.back.map digit,digit r.rhs⟩⟩

def finish (s : State) : Bool :=
  (s.rows.all fun r => !unit r.rhs) && ModThreeDense.decide (divide s)

private theorem dot_digits {xs : List E} (hx : ∀ x ∈ xs,unit x = false) (a : List E) :
    three (ModThreeDense.dot (xs.map digit) (a.map residue)) = dot xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,ModThreeDense.dot,three_add,three_mul,three_digit x (hx x (by simp)),dot,
        ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))]

theorem finish_exact {s : State} (hw : Width 0 s) (hb : Parked s) :
    finish s = true ↔ Feasible 0 s := by
  have divideWidth : ModThreeDense.Width s.parked (divide s).rows := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact (List.length_map _).trans (hw q hq).2
  have law (r : Row) (hr : r ∈ s.rows) (a : List E) :
      value r [] a = three (ModThreeDense.dot (r.back.map digit) (a.map residue)) := by
    rw [dot_digits (hb r hr)]
    simp [value,List.eq_nil_of_length_eq_zero (hw r hr).1,dot]
  have neg_eq : ∀ b : Bool, (!b) = true ↔ b = false := by decide +kernel
  simp only [finish,Bool.and_eq_true,List.all_eq_true,neg_eq,ModThreeDense.decide_exact]
  change ((∀ r ∈ s.rows,unit r.rhs = false) ∧
    ModThreeDense.Width s.parked (divide s).rows ∧ ModThreeDense.Satisfiable s.parked (divide s).rows) ↔ _
  constructor
  · rintro ⟨rhs,_,a,ha,model⟩
    let lifted := a.map embed
    have residues : lifted.map residue = a := by simp [lifted,List.map_map,Function.comp_def,residue_embed]
    refine ⟨[],lifted,rfl,by simp [lifted,ha],?_⟩
    intro r hr
    rw [law r hr,residues,← three_digit r.rhs (rhs r hr)]
    apply congrArg three
    exact model ⟨r.back.map digit,digit r.rhs⟩ (List.mem_map_of_mem hr)
  · rintro ⟨a,b,ha,hbLen,model⟩
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    have rhs : ∀ r ∈ s.rows,unit r.rhs = false := by
      intro r hr
      rw [← model r hr,law r hr]
      have all : ∀ x : F,unit (three x) = false := by decide +kernel
      exact all _
    refine ⟨rhs,divideWidth,b.map residue,by simp [hbLen],?_⟩
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply three_injective
    rw [three_digit _ (rhs q hq),← law q hq]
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

namespace Projection

def lowerValue (r : Row) (a b : List F) : F :=
  ModThreeDense.dot (r.front.map residue) a + ModThreeDense.dot (r.back.map residue) b

def LowerModels (s : State) (a b : List F) : Prop :=
  ∀ r ∈ s.rows,lowerValue r a b = residue r.rhs

def Lifted (s : State) (a b : List F) : Prop :=
  ∃ x y : List E,x.map residue = a ∧ y.map residue = b ∧ Models s x y

private theorem residue_add : ∀ x y : E,residue (x+y) = residue x+residue y := by decide +kernel
private theorem residue_sub : ∀ x y : E,residue (x-y) = residue x-residue y := by decide +kernel
private theorem residue_mul : ∀ x y : E,residue (x*y) = residue x*residue y := by decide +kernel
private theorem residue_zero : residue 0 = 0 := by decide +kernel

private theorem lower_dot (xs ys : List E) :
    residue (dot xs ys) = ModThreeDense.dot (xs.map residue) (ys.map residue) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [dot,residue_add,residue_mul,ih,List.map_cons,ModThreeDense.dot]

theorem lower_value (r : Row) (x y : List E) :
    residue (value r x y) = lowerValue r (x.map residue) (y.map residue) := by
  simp only [value,lowerValue,residue_add,lower_dot]

private theorem mapped_embed (a : List F) : (a.map embed).map residue = a := by
  simp [List.map_map,Function.comp_def,residue_embed]

theorem lower_of_lifted {s : State} {a b : List F} (h : Lifted s a b) : LowerModels s a b := by
  obtain ⟨x,y,hx,hy,model⟩ := h
  intro r hr
  rw [← hx,← hy,← lower_value,model r hr]

def keepHead (s : State) : Bool := (pivot s).isNone
def nextBack (s : State) (x : F) (b : List F) : List F :=
  if keepHead s then x :: b else b

private theorem gap_clear {p r : Row} (sameF : r.front.length = p.front.length)
    (sameB : r.back.length = p.back.length) (x : E) (a b : List E) :
    value (clear p r) a b - (clear p r).rhs =
      lead p * (value r (x::a) b - r.rhs) - lead r * (value p (x::a) b - p.rhs) := by
  have tailEq : r.front.tail.length = p.front.tail.length := by simp [List.length_tail,sameF]
  simp only [value,clear,dot_blend tailEq,dot_blend sameB,mix,dot_head,lead]
  ring

private theorem lower_postpone (r : Row) (fresh : r.front ≠ []) (x : F) (a b : List F) :
    lowerValue (postpone r) a (x::b) = lowerValue r (x::a) b := by
  have h := congrArg residue (postpone_exact r fresh (embed x) (a.map embed) (b.map embed))
  simpa only [lower_value,List.map_cons,mapped_embed,residue_embed] using h

theorem lower_step {s : State} {n : Nat} (hw : Width (n+1) s) {x : F} {a b : List F}
    (model : LowerModels s (x::a) b) : LowerModels (step s) a (nextBack s x b) := by
  cases choice : pivot s with
  | none =>
    intro r hr
    simp only [step,choice] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simp only [nextBack,keepHead,choice,Option.isNone_none,ite_true]
    exact (lower_postpone q (nonempty_front (hw q hq).1) x a b).trans (model q hq)
  | some p =>
    have hp := List.mem_of_find?_eq_some choice
    intro r hr
    simp only [step,choice] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have gap := congrArg residue
      (gap_clear ((hw q hq).1.trans (hw p hp).1.symm) ((hw q hq).2.trans (hw p hp).2.symm)
        (embed x) (a.map embed) (b.map embed))
    simp only [residue_sub,residue_mul,lower_value,mapped_embed,List.map_cons,residue_embed,
      model q hq,model p hp,sub_self,mul_zero] at gap
    simpa [nextBack,keepHead,choice] using sub_eq_zero.mp gap

private theorem lower_head (p : Row) (x : F) (a b : List F) :
    lowerValue p (x::a) b =
      residue (lead p)*x + (ModThreeDense.dot (p.front.tail.map residue) a +
        ModThreeDense.dot (p.back.map residue) b) := by
  cases h : p.front <;>
    simp [lowerValue,h,lead,residue_zero,ModThreeDense.dot,add_assoc]

theorem lift_step {s : State} {n : Nat} (hw : Width (n+1) s) {x : F} {a b : List F}
    (model : LowerModels s (x::a) b) :
    Lifted s (x::a) b ↔ Lifted (step s) a (nextBack s x b) := by
  cases choice : pivot s with
  | none =>
    simp only [step,choice,Lifted,Models,nextBack,keepHead,Option.isNone_none,ite_true]
    constructor
    · rintro ⟨xs,ys,ha,hb,solved⟩
      cases xs with
      | nil => simp at ha
      | cons v vs =>
        obtain ⟨hv,hs⟩ := List.cons.inj ha
        refine ⟨vs,v::ys,hs,by simp [hv,hb],?_⟩
        intro r hr
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        rw [postpone_exact q (nonempty_front (hw q hq).1)]
        exact solved q hq
    · rintro ⟨xs,ys,ha,hb,solved⟩
      cases ys with
      | nil => simp at hb
      | cons v vs =>
        obtain ⟨hv,hs⟩ := List.cons.inj hb
        refine ⟨v::xs,vs,by simp [hv,ha],hs,?_⟩
        intro r hr
        rw [← postpone_exact r (nonempty_front (hw r hr).1)]
        exact solved _ (List.mem_map_of_mem hr)
  | some p =>
    have hp := List.mem_of_find?_eq_some choice
    have invertible : unit (lead p) = true := List.find?_some (p := unit ∘ lead) choice
    have clearLaw (r : Row) (hr : r ∈ s.rows) (v : E) (xs ys : List E)
        (hpModel : value p (v::xs) ys = p.rhs) :=
      clear_exact ((hw r hr).1.trans (hw p hp).1.symm) ((hw r hr).2.trans (hw p hp).2.symm)
        invertible v xs ys hpModel
    simp only [step,choice,Lifted,Models,nextBack,keepHead,Option.isNone_some,Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨xs,ys,ha,hb,solved⟩
      cases xs with
      | nil => simp at ha
      | cons v vs =>
        refine ⟨vs,ys,(List.cons.inj ha).2,hb,?_⟩
        intro r hr
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        exact (clearLaw q hq v vs ys (solved p hp)).mpr (solved q hq)
    · rintro ⟨xs,ys,ha,hb,solved⟩
      let v := (lead p)^5 * (p.rhs-(dot p.front.tail xs+dot p.back ys))
      have equation : value p (v::xs) ys = p.rhs := by
        rw [value,dot_head]
        change lead p*v + dot p.front.tail xs + dot p.back ys = p.rhs
        dsimp only [v]
        rw [mul_cancelPivot _ invertible]
        ring
      have lowActual := congrArg residue equation
      simp only [lower_value,List.map_cons,ha,hb,lower_head] at lowActual
      have lowExpected := model p hp
      rw [lower_head] at lowExpected
      have eq : residue (lead p) * (residue v-x) = 0 := by
        linear_combination lowActual-lowExpected
      have nonzero : residue (lead p) ≠ 0 := by simpa [unit] using invertible
      have read : residue v = x := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nonzero)
      refine ⟨v::xs,ys,by simp [read,ha],hb,?_⟩
      intro r hr
      exact (clearLaw r hr v xs ys equation).mp (solved _ (List.mem_map_of_mem hr))

def keep : List Bool → List F → List F
  | true::flags,x::xs => x :: keep flags xs
  | false::flags,_::xs => keep flags xs
  | _,_ => []

private def flags : Nat → State → List Bool
  | 0,_ => []
  | n+1,s => keepHead s :: flags n (step s)

private theorem flags_length (n : Nat) (s : State) : (flags n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [flags,ih]

def record (s : List Bool × State) : List Bool × State :=
  match pivot s.2 with
  | none => (true :: s.1,⟨s.2.parked+1,s.2.rows.map postpone⟩)
  | some r => (false :: s.1,⟨s.2.parked,s.2.rows.map (clear r)⟩)

theorem record_eq (s : List Bool × State) :
    record s = (keepHead s.2 :: s.1, step s.2) := by
  cases h : pivot s.2 <;> simp [record,keepHead,step,h]

def collect (q : Input) : List Bool × State := record^[q.width] ([],start q)

private theorem record_exact (n : Nat) (s : List Bool × State) :
    record^[n] s = ((flags n s.2).reverse ++ s.1,step^[n] s.2) := by
  induction n generalizing s with
  | zero => simp [flags]
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    simp [record_eq,flags,List.reverse_cons,List.append_assoc]

theorem collect_exact (q : Input) :
    collect q = ((flags q.width (start q)).reverse,step^[q.width] (start q)) := by
  simp [collect,record_exact]

private theorem lift_all {s : State} {n : Nat} (hw : Width n s) {a b : List F}
    (len : a.length = n) (model : LowerModels s a b) :
    Lifted s a b ↔ Lifted (step^[n] s) [] ((keep (flags n s) a).reverse ++ b) := by
  induction n generalizing s a b with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    rfl
  | succ n ih =>
    cases a with
    | nil => simp at len
    | cons x xs =>
      have lenTail : xs.length = n := by simpa using len
      rw [lift_step hw model,ih (width_step hw) lenTail (lower_step hw model),Function.iterate_succ_apply]
      cases parked : keepHead s <;> simp [nextBack,flags,keep,parked,List.reverse_cons,List.append_assoc]

private theorem final_lift {s : State} (hw : Width 0 s) (hp : Parked s) (a : List F) :
    Lifted s [] a ↔ (s.rows.all (fun r => !unit r.rhs) = true) ∧ ModThreeDense.Holds (divide s).rows a := by
  have law (r : Row) (hr : r ∈ s.rows) (y : List E) :
      value r [] y = three (ModThreeDense.dot (r.back.map digit) (y.map residue)) := by
    rw [dot_digits (hp r hr)]
    simp [value,List.eq_nil_of_length_eq_zero (hw r hr).1,dot]
  constructor
  · rintro ⟨x,y,hx,hy,model⟩
    have empty : x = [] := by simpa using hx
    subst x
    have rhs (r : Row) (hr : r ∈ s.rows) : unit r.rhs = false := by
      rw [← model r hr,law r hr]
      have fact : ∀ t : F,unit (three t) = false := by decide +kernel
      exact fact _
    refine ⟨List.all_eq_true.mpr (fun r hr => by simp [rhs r hr]),?_⟩
    intro row used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    apply three_injective
    change three (ModThreeDense.dot (r.back.map digit) a) = three (digit r.rhs)
    rw [← hy,← law r hr,three_digit r.rhs (rhs r hr)]
    exact model r hr
  · rintro ⟨rhs,model⟩
    refine ⟨[],a.map embed,rfl,mapped_embed a,?_⟩
    intro r hr
    have ok : unit r.rhs = false := by simpa using List.all_eq_true.mp rhs r hr
    rw [law r hr,mapped_embed,← three_digit r.rhs ok]
    exact congrArg three (model ⟨r.back.map digit,digit r.rhs⟩ (List.mem_map_of_mem hr))

def inflate : List Bool → List F → List F
  | true::flags, a => a.headD 0 :: inflate flags a.tail
  | false::flags, a => 0 :: inflate flags a
  | [],_ => []

theorem inflate_length (flags : List Bool) (a : List F) : (inflate flags a).length = flags.length := by
  induction flags generalizing a with
  | nil => rfl
  | cons b flags ih => cases b <;> simp [inflate,ih]

private theorem dot_inflate (flags : List Bool) (a b : List F) :
    ModThreeDense.dot (inflate flags b) a = ModThreeDense.dot b (keep flags a) := by
  induction flags generalizing a b with
  | nil => cases b <;> simp [inflate,keep,ModThreeDense.dot]
  | cons f flags ih =>
    cases a with
    | nil => cases b <;> cases f <;> rfl
    | cons x xs =>
      cases f
      · simp [inflate,keep,ModThreeDense.dot,ih]
      · cases b <;> simp [inflate,keep,ModThreeDense.dot,ih]

private theorem dot_append {a b : List F} (same : a.length = b.length) (x y : List F) :
    ModThreeDense.dot (a++x) (b++y) = ModThreeDense.dot a b + ModThreeDense.dot x y := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [ModThreeDense.dot]
  | cons f fs ih =>
    cases b with
    | nil => simp at same
    | cons g gs =>
      have tail : fs.length = gs.length := by simpa using same
      simp [ModThreeDense.dot,ih tail,add_assoc]

private theorem dot_reverse {a b : List F} (len : a.length = b.length) :
    ModThreeDense.dot a.reverse b.reverse = ModThreeDense.dot a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [ModThreeDense.dot]
  | cons f fs ih =>
    cases b with
    | nil => simp at len
    | cons g gs =>
      have tail : fs.length = gs.length := by simpa using len
      have revLength : fs.reverse.length = gs.reverse.length := by simpa using tail
      rw [List.reverse_cons,List.reverse_cons,dot_append revLength,ih tail]
      simp [ModThreeDense.dot,add_comm]

def initial (q : Input) : ModThreeDense.Input :=
  ⟨q.width,q.rows.map fun r => ⟨r.front.map residue,residue r.rhs⟩⟩

def scatter (flags : List Bool) (r : ModThreeDense.Row) : ModThreeDense.Row :=
  ⟨inflate flags r.coeffs.reverse,r.rhs⟩

def checkedOutput (q : Input) (final : List Bool × State) : Option ModThreeDense.Input :=
  if final.2.rows.all (fun r => !unit r.rhs) then
    some ⟨q.width,(initial q).rows ++ (divide final.2).rows.map (scatter final.1.reverse)⟩
  else none

def project (q : Input) : Option ModThreeDense.Input := checkedOutput q (collect q)

private theorem initial_exact (q : Input) (hw : Width q.width (start q)) (a : List F) :
    ModThreeDense.Holds (initial q).rows a ↔ LowerModels (start q) a [] := by
  unfold LowerModels ModThreeDense.Holds initial
  simp only [List.forall_mem_map]
  exact forall_congr' fun r => imp_congr_right (fun hr => by
    simp [lowerValue,ModThreeDense.dot,List.eq_nil_of_length_eq_zero (hw r hr).2])

private theorem keep_length (n : Nat) (s : State) (a : List F) (len : a.length = n) :
    (keep (flags n s) a).length + s.parked = (step^[n] s).parked := by
  induction n generalizing s a with
  | zero => simp [keep,flags]
  | succ n ih =>
    cases a with
    | nil => simp at len
    | cons x tail =>
      have lt : tail.length = n := by simpa using len
      have used := ih (step s) tail lt
      rw [Function.iterate_succ_apply]
      cases h : pivot s with
      | none =>
        simp only [flags,keepHead,h,Option.isNone_none,keep,List.length_cons]
        simp only [step,h] at used ⊢
        omega
      | some p =>
        simp only [flags,keepHead,h,Option.isNone_some,keep]
        simpa only [step,h] using used

theorem project_width {q : Input} {out : ModThreeDense.Input} (hw : Width q.width (start q))
    (hit : project q = some out) : out.width = q.width ∧ ModThreeDense.Width out.width out.rows := by
  rw [project,collect_exact] at hit
  unfold checkedOutput at hit
  split at hit
  · cases hit
    refine ⟨rfl,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with initialRow | finalRow
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp initialRow
      exact (List.length_map _).trans (hw p hp).1
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp finalRow
      simp [scatter,inflate_length,flags_length]
  · simp at hit

theorem project_exact (q : Input) (hw : Width q.width (start q)) {a : List F} (len : a.length = q.width) :
    (∃ out,project q = some out ∧ ModThreeDense.Holds out.rows a) ↔ Lifted (start q) a [] := by
  let s := step^[q.width] (start q)
  let plan := flags q.width (start q)
  have hp0 : Parked (start q) := by
    intro r hr x hx
    have empty := List.eq_nil_of_length_eq_zero (hw r hr).2
    simp [empty] at hx
  obtain ⟨width,parked,_⟩ := elimination hw hp0
  have count : (keep plan a).length = s.parked := by
    simpa [s,plan,start] using keep_length q.width (start q) a len
  have scattered : ModThreeDense.Holds ((divide s).rows.map (scatter plan)) a ↔
      ModThreeDense.Holds (divide s).rows (keep plan a).reverse := by
    unfold ModThreeDense.Holds
    simp only [List.forall_mem_map]
    apply forall_congr' fun r => imp_congr_right fun used => ?_
    have lenR : r.coeffs.length = s.parked := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
      exact (List.length_map _).trans (width p hp).2
    simp only [scatter,dot_inflate]
    have same : r.coeffs.length = (keep plan a).reverse.length := by
      rw [List.length_reverse,lenR,count]
    have dotEq := dot_reverse same
    rw [List.reverse_reverse] at dotEq
    rw [dotEq]
  have reduced : LowerModels (start q) a [] → (Lifted (start q) a [] ↔
      (s.rows.all (fun r => !unit r.rhs) = true) ∧ ModThreeDense.Holds (divide s).rows (keep plan a).reverse) := by
    intro lower
    simpa [s,plan] using (lift_all hw len lower).trans (final_lift width parked _)
  have decomp : ∀ (rows : List ModThreeDense.Row),
      ModThreeDense.Holds ((initial q).rows ++ rows) a ↔
        LowerModels (start q) a [] ∧ ModThreeDense.Holds rows a := by
    intro rows
    unfold ModThreeDense.Holds
    simp only [List.forall_mem_append]
    exact and_congr_left fun _ => initial_exact q hw a
  rw [project,collect_exact]
  change (∃ out,checkedOutput q (plan.reverse,s) = some out ∧ _) ↔ _
  by_cases right : (s.rows.all fun r => !unit r.rhs) = true
  · simp only [checkedOutput,right,ite_true,List.reverse_reverse,Option.some.injEq,exists_eq_left']
    rw [decomp,scattered]
    exact ⟨fun ⟨lower,lift⟩ => (reduced lower).mpr ⟨right,lift⟩,fun lift =>
      ⟨lower_of_lifted lift,((reduced (lower_of_lifted lift)).mp lift).2⟩⟩
  · simp only [checkedOutput,right,ite_false,reduceCtorEq,false_and,exists_false, false_iff]
    exact fun lift => right (((reduced (lower_of_lifted lift)).mp lift).1)

end Projection

end CanonicalResidual.ModNineDense
