import ModThreeDense
import Mathlib.Tactic.LinearCombination

/-! Share one pivot trace among affine forms and compare their complete free coefficients. -/
namespace CanonicalResidual.ModThreeDense.Signatures

abbrev Trace := List (Option Row)
abbrev State := Trace × System

set_option maxHeartbeats 1800000
set_option maxRecDepth 14500

def trace : Nat → System → Trace
  | 0,_ => []
  | n+1,sys => pivotOf sys :: trace n (step sys)

def forward (s : State) : State :=
  let p := pivotOf s.2
  (p :: s.1,p.elim (s.2.map drop) (fun row => s.2.map (clear row)))

theorem forward_rows (s : State) : (forward s).2 = step s.2 := by
  unfold forward step pivotOf
  dsimp only
  cases s.2.find? (fun e => lead e != 0) <;> rfl

def collect (q : Input) : State := forward^[q.width] ([],q.rows)

private theorem forward_trace (n : Nat) (s : State) :
    ((forward^[n] s).1.reverse) = s.1.reverse ++ trace n s.2 := by
  induction n generalizing s with
  | zero => simp [trace]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,forward_rows]
    simp [forward,trace,List.append_assoc]

private theorem forward_system (n : Nat) (s : State) : (forward^[n] s).2 = step^[n] s.2 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih,forward_rows,Function.iterate_succ_apply]

def prepare (q : Input) : Option Trace :=
  let result := collect q
  if result.2.all (fun e => e.rhs == 0) then some result.1.reverse else none

theorem prepare_exact (q : Input) (width : Width q.width q.rows) :
    prepare q = if decide q then some (trace q.width q.rows) else none := by
  unfold prepare collect
  dsimp only
  rw [forward_system,forward_trace]
  have valid : checks q = true := by
    simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using width
  simp [decide,valid]

def advance (p : Option Row) (e : Row) : Row := p.elim (drop e) (fun r => substitute r e)

def emitted (p : Option Row) (e : Row) : F := p.elim (lead e) (fun _ => 0)

def normal : Trace → Row → Row
  | [],e => ⟨[],e.rhs⟩
  | p :: tail,e =>
    let rest := normal tail (advance p e)
    ⟨emitted p e :: rest.coeffs,rest.rhs⟩

def record (s : List F × Row) (p : Option Row) : List F × Row :=
  (emitted p s.2 :: s.1,advance p s.2)

def signature (ps : Trace) (e : Row) : Row :=
  let out := ps.foldl record ([],e)
  ⟨out.1.reverse,out.2.rhs⟩

private theorem record_exact (ps : Trace) (start : List F × Row) :
    let done := ps.foldl record start
    (done.1.reverse,done.2.rhs) =
      (start.1.reverse ++ (normal ps start.2).coeffs,(normal ps start.2).rhs) := by
  induction ps generalizing start with
  | nil => simp [normal]
  | cons p tail ih =>
    simp only [List.foldl_cons]
    rw [ih (record start p)]
    simp [record,normal,List.append_assoc]

theorem signature_exact (ps : Trace) (e : Row) : signature ps e = normal ps e := by
  have pair := record_exact ps ([],e)
  simpa only [signature,List.reverse_nil,List.nil_append] using
    congrArg (fun p : List F × F => Row.mk p.1 p.2) pair

theorem trace_length (n : Nat) (sys : System) : (trace n sys).length = n := by
  induction n generalizing sys with
  | zero => rfl
  | succ n ih => simp [trace,ih]

theorem normal_length (ps : Trace) (e : Row) : (normal ps e).coeffs.length = ps.length := by
  induction ps generalizing e with
  | nil => rfl
  | cons p tail ih => simp [normal,ih]

private theorem advance_width {n : Nat} {sys : System} {e : Row}
    (width : Width (n+1) sys) (len : e.coeffs.length = n+1) :
    (advance (pivotOf sys) e).coeffs.length = n := by
  cases h : pivotOf sys with
  | none => simp [advance,drop,List.length_tail,len]
  | some p =>
    have hp : p ∈ sys := List.mem_of_find?_eq_some h
    simp [advance,substitute,List.length_zip,List.length_tail,len,width p hp]

theorem normal_value {n : Nat} {sys : System} (width : Width n sys)
    {e : Row} (len : e.coeffs.length = n) {a : List F} (length : a.length = n) (holds : Holds sys a) :
    value (normal (trace n sys) e) a = value e a := by
  induction n generalizing sys e a with
  | zero =>
    have empty : a = [] := List.eq_nil_of_length_eq_zero length
    have coeff : e.coeffs = [] := List.eq_nil_of_length_eq_zero len
    simp [empty,coeff,trace,normal,value,dot]
  | succ n ih =>
    cases a with
    | nil => simp at length
    | cons b a =>
      have half := (holds_cons_iff width b a).mp holds
      have lenTail : a.length = n := by simpa using length
      have recur := ih (width_step width) (advance_width width len) lenTail half.1
      cases h : pivotOf sys with
      | none =>
        have rest : value (normal (trace n (step sys)) (drop e)) a = value (drop e) a := by
          simpa only [advance,h,Option.elim_none] using recur
        rw [value_cons e b a,← rest]
        simp [trace,normal,h,emitted,advance,value,dot,add_sub_assoc]
      | some p =>
        have lifts := substitute_value p e
          (len.trans (width p (List.mem_of_find?_eq_some h)).symm) (pivot_lead h) (half.2 p h)
        have rest : value (normal (trace n (step sys)) (substitute p e)) a =
            value (substitute p e) a := by simpa only [advance,h,Option.elim_some] using recur
        simpa [trace,normal,h,emitted,advance,value,dot] using rest.trans lifts

def freeValues : Trace → List F → List F
  | none :: ps,x :: xs => x :: freeValues ps xs
  | some _ :: ps,_ :: xs => 0 :: freeValues ps xs
  | _,_ => []

theorem normal_mask (ps : Trace) (e : Row) (a : List F) :
    value (normal ps e) a = value (normal ps e) (freeValues ps a) := by
  induction ps generalizing e a with
  | nil => cases a <;> rfl
  | cons p ps ih =>
    cases a with
    | nil => cases p <;> rfl
    | cons b a =>
      cases p with
      | none =>
        have h := ih (advance none e) a
        simpa only [normal,emitted,Option.elim_none,value,dot,freeValues,add_sub_assoc] using
          congrArg (lead e * b + ·) h
      | some p =>
        simpa only [normal,emitted,Option.elim_some,value,dot,freeValues,zero_mul,zero_add] using
          ih (advance (some p) e) a

theorem choose_free {n : Nat} {sys : System} (width : Width n sys) (feasible : Satisfiable n sys)
    {seeds : List F} (len : seeds.length = n) :
    ∃ a,a.length = n ∧ Holds sys a ∧ freeValues (trace n sys) a = freeValues (trace n sys) seeds := by
  induction n generalizing sys seeds with
  | zero =>
    obtain ⟨a,lenA,model⟩ := feasible
    exact ⟨a,lenA,model,rfl⟩
  | succ n ih =>
    cases seeds with
    | nil => simp at len
    | cons b seeds =>
      obtain ⟨a,lenA,model,agrees⟩ := ih (width_step width) ((step_exact width).mpr feasible)
        (by simpa using len : seeds.length = n)
      cases choice : pivotOf sys with
      | none =>
        exact ⟨b :: a,by simp [lenA],(holds_cons_iff width b a).mpr ⟨model,by simp [choice]⟩,
          by simp [trace,choice,freeValues,agrees]⟩
      | some p =>
        let head := solveHead p a
        have selected (r : Row) (h : pivotOf sys = some r) : dot r.coeffs (head :: a) = r.rhs := by
          have eq := Option.some.inj (choice.symm.trans h)
          subst r
          exact solveHead_spec (pivot_lead choice) a
        exact ⟨head :: a,by simp [lenA],(holds_cons_iff width head a).mpr ⟨model,selected⟩,
          by simp [trace,choice,freeValues,agrees]⟩

private theorem dot_zero (cs : List F) (n : Nat) : dot cs (List.replicate n 0) = 0 := by
  induction cs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n <;> simp [dot,List.replicate_succ,ih]

private theorem dot_separates {cs ds : List F} (width : cs.length = ds.length)
    (agree : ∀ a : List F,a.length = cs.length → dot cs a = dot ds a) :
    cs = ds := by
  induction cs generalizing ds with
  | nil => simpa using width.symm
  | cons c cs ih =>
    cases ds with
    | nil => simp at width
    | cons d ds =>
      have same : cs.length = ds.length := Nat.add_right_cancel width
      have head : c = d := by
        let test : List F := 1 :: List.replicate cs.length 0
        simpa [test,dot,dot_zero] using agree test (by simp [test])
      have tail : cs = ds := ih same fun a ha => by
        simpa [dot] using agree (0 :: a) (by simp [ha])
      rw [head,tail]

theorem difference_exact {n : Nat} {sys : System} (width : Width n sys)
    (feasible : Satisfiable n sys) {x y : Row} (lenX : x.coeffs.length = n) (lenY : y.coeffs.length = n)
    (d : F) :
    let u := signature (trace n sys) x
    let v := signature (trace n sys) y
    (∀ a : List F,a.length = n → Holds sys a → value x a - value y a = d) ↔
      u.coeffs = v.coeffs ∧ d = v.rhs - u.rhs := by
  simp only [signature_exact]
  let u := normal (trace n sys) x
  let v := normal (trace n sys) y
  change (_ ↔ u.coeffs = v.coeffs ∧ d = v.rhs - u.rhs)
  constructor
  · intro invariant
    have every (seeds : List F) (len : seeds.length = n) : value u seeds - value v seeds = d := by
      obtain ⟨a,ha,model,free⟩ := choose_free width feasible len
      have ux : value u a = value u seeds := by
        rw [normal_mask,free,← normal_mask]
      have vy : value v a = value v seeds := by
        rw [normal_mask,free,← normal_mask]
      have hit := invariant a ha model
      rw [← normal_value width lenX ha model,← normal_value width lenY ha model] at hit
      change value u a - value v a = d at hit
      rwa [ux,vy] at hit
    have d_eq : d = v.rhs - u.rhs := by
      have atZero := every (List.replicate n 0) (List.length_replicate ..)
      simp only [value,dot_zero] at atZero
      linear_combination -atZero
    have lu : u.coeffs.length = n := (normal_length ..).trans (trace_length ..)
    have lv : v.coeffs.length = n := (normal_length ..).trans (trace_length ..)
    refine ⟨dot_separates (lu.trans lv.symm) ?_,d_eq⟩
    intro a ha
    have hit := every a (ha.trans lu)
    simp only [value,d_eq] at hit
    linear_combination hit
  · rintro ⟨same,rfl⟩ a ha model
    rw [← normal_value width lenX ha model,← normal_value width lenY ha model]
    change value u a - value v a = v.rhs - u.rhs
    simp only [value,same]
    ring

end CanonicalResidual.ModThreeDense.Signatures
