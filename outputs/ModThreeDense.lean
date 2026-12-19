import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Gaussian elimination over the three-element field, with fixed-size entries. -/
namespace CanonicalResidual.ModThreeDense

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev F := ZMod 3

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

structure Row where
  coeffs : List F
  rhs : F
  deriving DecidableEq

abbrev System := List Row

structure Input where
  width : Nat
  rows : System
  deriving DecidableEq

def dot : List F → List F → F
  | c :: cs,a :: as => c * a + dot cs as
  | _,_ => 0

def Width (n : Nat) (sys : System) : Prop := ∀ e ∈ sys,e.coeffs.length = n

def Holds (sys : System) (a : List F) : Prop := ∀ e ∈ sys,dot e.coeffs a = e.rhs

def Satisfiable (n : Nat) (sys : System) : Prop := ∃ a : List F,a.length = n ∧ Holds sys a

def combine (p e : F) (values : F × F) : F := p * values.1 - e * values.2

def lead (e : Row) : F := e.coeffs.headD 0

def drop (e : Row) : Row := ⟨e.coeffs.tail,e.rhs⟩

def clear (p e : Row) : Row :=
  ⟨(e.coeffs.tail.zip p.coeffs.tail).map (combine (lead p) (lead e)),
    combine (lead p) (lead e) (e.rhs,p.rhs)⟩

def step (sys : System) : System :=
  match sys.find? (fun e => lead e != 0) with
  | none => sys.map drop
  | some p => sys.map (clear p)

def checks (q : Input) : Bool := q.rows.all fun e => e.coeffs.length == q.width

def decide (q : Input) : Bool :=
  checks q && (step^[q.width] q.rows).all (fun e => e.rhs == 0)

private theorem dot_head (e : Row) (b : F) (a : List F) :
    dot e.coeffs (b :: a) = lead e * b + dot e.coeffs.tail a := by
  cases h : e.coeffs <;> simp [h,dot,lead]

private theorem dot_combine {es ps : List F} (same : es.length = ps.length)
    (c d : F) (a : List F) :
    dot ((es.zip ps).map (combine c d)) a = c * dot es a - d * dot ps a := by
  induction es generalizing ps a with
  | nil => cases ps <;> simp_all [dot]
  | cons x xs ih =>
    cases ps with
    | nil => simp at same
    | cons y ys =>
      cases a with
      | nil => simp [dot]
      | cons b bs =>
        simp only [List.length_cons,Nat.add_right_cancel_iff] at same
        simp only [List.zip_cons_cons,List.map_cons,dot,combine,ih same]
        ring

private theorem clear_exact (p e : Row) (same : e.coeffs.length = p.coeffs.length)
    (a : List F) (b : F) (pivot : lead p ≠ 0) (solved : dot p.coeffs (b :: a) = p.rhs) :
    dot (clear p e).coeffs a = (clear p e).rhs ↔ dot e.coeffs (b :: a) = e.rhs := by
  rw [dot_head] at solved ⊢
  have tailSame : e.coeffs.tail.length = p.coeffs.tail.length := by
    simp [List.length_tail,same]
  simp only [clear,dot_combine tailSame,combine]
  have relation :
      lead p * dot e.coeffs.tail a - lead e * dot p.coeffs.tail a -
          (lead p * e.rhs - lead e * p.rhs) =
        lead p * (lead e * b + dot e.coeffs.tail a - e.rhs) := by
    rw [← solved]
    ring
  rw [← sub_eq_zero (a := lead p * dot e.coeffs.tail a - lead e * dot p.coeffs.tail a),
    relation,mul_eq_zero,or_iff_right pivot,sub_eq_zero]

theorem width_step {n : Nat} {sys : System} (width : Width (n+1) sys) : Width n (step sys) := by
  cases selected : sys.find? (fun e => lead e != 0) with
  | none =>
    intro r hr
    simp only [step,selected] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simp [drop,List.length_tail,width e he]
  | some p =>
    intro r hr
    simp only [step,selected] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simp [clear,List.length_zip,List.length_tail,width e he,width p (List.mem_of_find?_eq_some selected)]

theorem step_exact {n : Nat} {sys : System} (width : Width (n+1) sys) :
    Satisfiable n (step sys) ↔ Satisfiable (n+1) sys := by
  cases selected : sys.find? (fun e => lead e != 0) with
  | none =>
    have zero (e : Row) (he : e ∈ sys) : lead e = 0 := by
      simpa using List.find?_eq_none.mp selected e he
    simp only [step,selected]
    constructor
    · rintro ⟨a,ha,model⟩
      refine ⟨0 :: a,by simp [ha],fun e he => ?_⟩
      rw [dot_head,zero e he,zero_mul,zero_add]
      exact model (drop e) (List.mem_map_of_mem he)
    · rintro ⟨a,ha,model⟩
      cases a with
      | nil => simp at ha
      | cons b tail =>
        refine ⟨tail,by simpa using ha,?_⟩
        intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        simpa only [dot_head,zero e he,zero_mul,zero_add,drop] using model e he
  | some p =>
    have inSystem := List.mem_of_find?_eq_some selected
    have pivot : lead p ≠ 0 := by
      simpa using List.find?_some (p := fun e => lead e != 0) selected
    have same (e : Row) (he : e ∈ sys) : e.coeffs.length = p.coeffs.length :=
      (width e he).trans (width p inSystem).symm
    simp only [step,selected]
    constructor
    · rintro ⟨a,ha,model⟩
      let b := (p.rhs - dot p.coeffs.tail a) / lead p
      have solved : dot p.coeffs (b :: a) = p.rhs := by
        rw [dot_head]
        have field : lead p * b = p.rhs - dot p.coeffs.tail a := by
          change lead p * ((p.rhs - dot p.coeffs.tail a) / lead p) = _
          rw [← mul_div_assoc,mul_comm (lead p),mul_div_cancel_right₀ _ pivot]
        rw [field,sub_add_cancel]
      refine ⟨b :: a,by simp [ha],fun e he => ?_⟩
      exact (clear_exact p e (same e he) a b pivot solved).mp
        (model (clear p e) (List.mem_map_of_mem he))
    · rintro ⟨a,ha,model⟩
      cases a with
      | nil => simp at ha
      | cons b tail =>
        refine ⟨tail,by simpa using ha,?_⟩
        intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        exact (clear_exact p e (same e he) tail b pivot (model p inSystem)).mpr (model e he)

theorem elimination_exact {n : Nat} {sys : System} (width : Width n sys) :
    (step^[n] sys).all (fun e => e.rhs == 0) = true ↔ Satisfiable n sys := by
  induction n generalizing sys with
  | zero =>
    simp only [Function.iterate_zero_apply,List.all_eq_true,beq_iff_eq]
    constructor
    · intro h
      exact ⟨[],rfl,fun e he => by
        have empty := List.eq_nil_of_length_eq_zero (width e he)
        simpa [empty,dot] using (h e he).symm⟩
    · rintro ⟨a,ha,model⟩ e he
      have empty := List.eq_nil_of_length_eq_zero (width e he)
      simpa [empty,dot] using (model e he).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih (width_step width),step_exact width]

theorem decide_exact (q : Input) :
    decide q = true ↔ Width q.width q.rows ∧ Satisfiable q.width q.rows := by
  simp only [decide,checks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  exact and_congr_right fun h => by simpa only [List.all_eq_true,beq_iff_eq] using elimination_exact h

def pivotOf (sys : System) : Option Row := sys.find? fun e => lead e != 0

theorem pivot_lead {sys : System} {p : Row} (hit : pivotOf sys = some p) : lead p ≠ 0 := by
  simpa using List.find?_some (p := fun e : Row => lead e != 0) hit

theorem holds_cons_iff {n : Nat} {sys : System} (width : Width (n+1) sys) (b : F) (a : List F) :
    Holds sys (b :: a) ↔ Holds (step sys) a ∧
      ∀ p, pivotOf sys = some p → dot p.coeffs (b :: a) = p.rhs := by
  cases choose : pivotOf sys with
  | none =>
    have found := choose
    unfold pivotOf at found
    have zero (r : Row) (hr : r ∈ sys) : lead r = 0 := by
      simpa using List.find?_eq_none.mp found r hr
    simp only [step,found]
    constructor
    · refine fun holds => ⟨?_,by simp⟩
      intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      simpa only [drop,dot_head,zero e he,zero_mul,zero_add] using holds e he
    · rintro ⟨tail,_⟩ e he
      simpa only [drop,dot_head,zero e he,zero_mul,zero_add] using tail (drop e) (List.mem_map_of_mem he)
  | some p =>
    have inRows : p ∈ sys := List.mem_of_find?_eq_some choose
    have same (e : Row) (he : e ∈ sys) : e.coeffs.length = p.coeffs.length :=
      (width e he).trans (width p inRows).symm
    have found := choose
    unfold pivotOf at found
    simp only [step,found]
    constructor
    · intro holds
      refine ⟨?_,fun r hr => (Option.some.inj hr) ▸ holds p inRows⟩
      intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      exact (clear_exact p e (same e he) a b (pivot_lead choose) (holds p inRows)).mpr (holds e he)
    · rintro ⟨tail,pivot⟩ e he
      exact (clear_exact p e (same e he) a b (pivot_lead choose) (pivot p rfl)).mp
        (tail (clear p e) (List.mem_map_of_mem he))

def value (r : Row) (a : List F) : F := dot r.coeffs a - r.rhs

theorem value_cons (r : Row) (b : F) (a : List F) :
    value r (b :: a) = lead r * b + value (drop r) a := by
  simp only [value,dot_head,drop]
  ring

def solveHead (p : Row) (tail : List F) : F :=
  (p.rhs - dot p.coeffs.tail tail) / lead p

theorem solveHead_spec {p : Row} (nonzero : lead p ≠ 0) (a : List F) :
    dot p.coeffs (solveHead p a :: a) = p.rhs := by
  rw [dot_head,solveHead,mul_comm (lead p),div_mul_cancel₀ _ nonzero,sub_add_cancel]

def substitute (p e : Row) : Row :=
  let scale := lead e / lead p
  ⟨(e.coeffs.tail.zip p.coeffs.tail).map (combine 1 scale), combine 1 scale (e.rhs,p.rhs)⟩

theorem substitute_value (p e : Row) (same : e.coeffs.length = p.coeffs.length)
    {b : F} {a : List F} (pivot : lead p ≠ 0) (holds : dot p.coeffs (b :: a) = p.rhs) :
    value (substitute p e) a = value e (b :: a) := by
  have tailSame : e.coeffs.tail.length = p.coeffs.tail.length := by simp [List.length_tail,same]
  have cancel : (lead e / lead p) * lead p = lead e := div_mul_cancel₀ _ pivot
  rw [dot_head] at holds
  rw [value_cons]
  simp only [substitute,value,drop,dot_combine tailSame,combine,one_mul]
  rw [← holds]
  calc
    _ = ((lead e / lead p) * lead p) * b + (dot e.coeffs.tail a - e.rhs) := by ring
    _ = _ := by rw [cancel]

end CanonicalResidual.ModThreeDense
