import ResidualBinaryFramePolynomial
import ResidualAffineFrameRankOneNative

/-! Turn a fixed number of parity equations into a Boolean polynomial on a binary frame. -/
namespace CanonicalResidual.BinaryFrameMonomials

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineBinaryAbsorption (binary)

abbrev Eqn := AffineEquation Nat

def center (f : CNF Nat) : List Nat :=
  ((TwoSAT.chosenLiterals f).filter Prod.snd).map Prod.fst

theorem center_reads (f : CNF Nat) : (center f).contains = TwoSAT.assignment f := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [center,TwoSAT.assignment,List.contains_iff_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨w,b⟩,⟨used,bit⟩,same⟩
    change w = v at same
    change b = true at bit
    subst w
    exact bit ▸ used
  · intro used
    exact ⟨(v,true),⟨used,rfl⟩,rfl⟩

def scopeNames (f : CNF Nat) (p : Polynomial) : List Nat := f.vars ++ p.flatten

def hasTerm (f : CNF Nat) (base : List Nat) (p : Polynomial) : Bool :=
  !(normalize (keys (ctx f base (scopeNames f p)) p)).isEmpty

theorem hasTerm_exact {f : CNF Nat} {base : List Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (zero : f.eval base.contains = true) (p : Polynomial) :
    hasTerm f base p = true ↔ ∃ a, f.eval (flip base a) = true ∧ eval p a = true := by
  unfold hasTerm
  have nonempty (ps : Polynomial) : (!ps.isEmpty) = true ↔ ps ≠ [] := by cases ps <;> simp
  rw [nonempty]
  exact decision_exact width zero (fun _ => List.mem_append_left _) p
    (fun _ hm v hv => List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hm,hv⟩))

def multiply (p q : Polynomial) : Polynomial := p.flatMap fun m => q.map (m ++ ·)

private theorem eval_append (p q : Polynomial) (a : Assignment) :
    eval (p ++ q) a = eval p a + eval q a := by
  simp only [eval,List.map_append,List.sum_append]

private theorem multiply_term (m : Monomial) (p : Polynomial) (a : Assignment) :
    eval (p.map (m ++ ·)) a = term m a * eval p a := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons n tail ih =>
    have rule : term (m ++ n) a = term m a * term n a := by
      simp only [term,List.all_append]
      cases m.all a <;> cases n.all a <;> rfl
    change term (m ++ n) a + eval (tail.map (m ++ ·)) a = term m a * (term n a + eval tail a)
    rw [rule,ih,mul_add]

theorem eval_multiply (p q : Polynomial) (a : Assignment) :
    eval (multiply p q) a = eval p a * eval q a := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons m tail ih =>
    change eval (q.map (m ++ ·) ++ multiply tail q) a = (term m a + eval tail a) * eval q a
    rw [eval_append,multiply_term,ih,add_mul]

def shift (base : List Nat) (e : Eqn) : Bool := e.rhs + (e.vars.map base.contains).sum

def linear (base : List Nat) (e : Eqn) : Polynomial :=
  let terms := e.vars.map fun v => [v]
  if shift base e then terms else [] :: terms

private theorem eval_singletons (vs : List Nat) (a : Assignment) :
    eval (vs.map fun v => [v]) a = (vs.map a).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    change (a v && true) + eval (rest.map fun n => [n]) a = a v + (rest.map a).sum
    rw [Bool.and_true,ih]

theorem linear_exact (base : List Nat) (e : Eqn) (a : Assignment) :
    eval (linear base e) a = true ↔ e.Holds (flip base a) := by
  have parity : (e.vars.map (flip base a)).sum =
      (e.vars.map base.contains).sum + (e.vars.map a).sum := by
    change (e.vars.map (fun v => base.contains v + a v)).sum = _
    rw [List.sum_map_add]
  have formula : eval (linear base e) a = (!(shift base e)) + (e.vars.map a).sum := by
    cases h : shift base e
    · simp only [linear,h,Bool.false_eq_true,ite_false,Bool.not_false]
      have head : eval ([] :: e.vars.map (fun v => [v])) a =
          true + eval (e.vars.map fun v => [v]) a := rfl
      rw [head,eval_singletons]
    · simp only [linear,h,ite_true,eval_singletons,Bool.not_true,← Bool.zero_eq_false,zero_add]
  rw [formula,AffineEquation.Holds,parity]
  unfold shift
  cases e.rhs <;> cases (e.vars.map base.contains).sum <;> cases (e.vars.map a).sum <;> decide

def product : Nat → List Nat → XORSAT.System → Polynomial
  | 0, _, _ => [[]]
  | k+1, base, es => multiply (linear base (es.headD ⟨[],false⟩)) (product k base es.tail)

theorem product_exact (k : Nat) (base : List Nat) (es : XORSAT.System)
    (bound : es.length ≤ k) (a : Assignment) :
    eval (product k base es) a = true ↔ es.Holds (flip base a) := by
  have finish (p q : Bool) : p * q = true ↔ p = true ∧ q = true := by
    cases p <;> cases q <;> decide
  induction k generalizing es with
  | zero =>
    have nil : es = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound)
    subst es
    simp [product,eval,term,AffineSystem.Holds,Bool.zero_eq_false]
  | succ k ih =>
    have short : es.tail.length ≤ k := by cases es <;> simp_all
    have tail := ih es.tail short
    simp only [product,eval_multiply,finish,linear_exact,tail]
    cases es with
    | nil => simp [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
    | cons e es => simp only [List.headD_cons,List.tail_cons,AffineSystem.Holds,List.forall_mem_cons]

private theorem invert (base : List Nat) (a : Assignment) :
    flip base (flip base a) = a := by
  funext v
  change base.contains v + (base.contains v + a v) = a v
  cases base.contains v <;> cases a v <;> rfl

def solveCap (k : Nat) (s : State) : Option Bool :=
  if decide (s.1.length ≤ k) && s.2.all binary then
    let base := center s.2
    if s.2.eval base.contains then some (hasTerm s.2 base (product k base s.1)) else some false
  else none

theorem solveCap_domain (k : Nat) (s : State) :
    (solveCap k s).isSome = true ↔ s.1.length ≤ k ∧ ∀ r ∈ s.2, r.length ≤ 2 := by
  unfold solveCap
  by_cases h : (decide (s.1.length ≤ k) && s.2.all binary) = true
  · rw [ite_eq_left h]
    have caps := Bool.and_eq_true_iff.mp h
    have limits : s.1.length ≤ k ∧ ∀ r ∈ s.2, r.length ≤ 2 :=
      ⟨of_decide_eq_true caps.1,fun r hr => of_decide_eq_true (List.all_eq_true.mp caps.2 r hr)⟩
    exact ⟨fun _ => limits,fun _ => by dsimp only; split <;> rfl⟩
  · simp only [h,ite_false,Option.isSome_none,Bool.false_eq_true,false_iff]
    exact fun ⟨bound,width⟩ => h (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true bound,List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)⟩)

theorem solveCap_exact {k : Nat} {s : State} {b : Bool} (found : solveCap k s = some b) :
    b = true ↔ Satisfiable s := by
  have limits := (solveCap_domain k s).mp (by simp [found])
  obtain ⟨cap,width⟩ := limits
  have check : (decide (s.1.length ≤ k) && s.2.all binary) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true cap,List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)⟩
  let base := center s.2
  change (if decide (s.1.length ≤ k) && s.2.all binary then
    if s.2.eval base.contains then some (hasTerm s.2 base (product k base s.1)) else some false
    else none) = some b at found
  rw [ite_eq_left check] at found
  by_cases live : s.2.eval base.contains = true
  · rw [ite_eq_left live] at found
    have same : hasTerm s.2 base (product k base s.1) = b := Option.some.inj found
    rw [← same,hasTerm_exact width live]
    constructor
    · rintro ⟨a,frame,hit⟩
      exact ⟨flip base a,(product_exact k base s.1 cap a).mp hit,frame⟩
    · rintro ⟨a,affine,frame⟩
      refine ⟨flip base a,by simpa only [invert] using frame,(product_exact k base s.1 cap _).mpr ?_⟩
      rwa [invert]
  · rw [ite_eq_right live] at found
    have eq : false = b := Option.some.inj found
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,_,frame⟩
    exact live ((center_reads s.2).symm ▸ TwoSAT.eval_assignment_of_satisfiable width ⟨a,frame⟩)

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  match AffineFrameRankOne.decideCNF f with
  | some b => some b
  | none => solveCap k (AffineAbsorption.reduce (f,[]))

theorem decideCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : AffineFrameRankOne.decideCNF f with
  | none =>
    have exactness := solveCap_exact (by simpa [decideCNF,old] using found :
      solveCap k (AffineAbsorption.reduce (f,[])) = some b)
    exact exactness.trans (by simpa [Satisfiable] using AffineAbsorption.reduce_context (f,[]) [] (by
      intro v hv
      simp [CNF.mem_vars] at hv))
  | some c =>
    have same : c = b := by simpa [decideCNF,old] using found
    subst b
    exact AffineFrameRankOne.decideCNF_exact old

theorem decideCNF_retains (k : Nat) {f : CNF Nat} {b : Bool}
    (found : AffineFrameRankOne.decideCNF f = some b) : decideCNF k f = some b := by
  simp [decideCNF,found]

end CanonicalResidual.BinaryFrameMonomials
