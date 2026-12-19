import ResidualJointPivotImplication
import ResidualPairProjectionNative

/-! Check implication into a bounded disjunction by streaming choices of false clauses. -/
namespace CanonicalResidual.JointPhaseCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineCertificate (assumptions assumptions_poly)
open PairProjection (disjoin)

abbrev Phases := List (CNF Nat)
abbrev Input := CNF Nat × Phases
abbrev Query := CNF Nat × (Phases × Clause Nat)

private def refutes (f : CNF Nat) (r : Clause Nat) : Bool := !TwoSAT.solve (f ++ assumptions r)

def testTuples : Nat → Query → Bool
  | 0, (f,_,accumulated) => refutes f accumulated
  | n+1, (f,fs,accumulated) => (fs.headD [[]]).all fun r => testTuples n (f,fs.tail,accumulated ++ r)

def disjunction : Nat → Phases → CNF Nat
  | 0, _ => [[]]
  | n+1, fs => disjoin (fs.headD [[]]) (disjunction n fs.tail)

def tupleCount : Nat → Phases → Nat
  | 0, _ => 1
  | n+1, fs => (fs.headD ([[]] : CNF Nat)).length * tupleCount n fs.tail

theorem disjunction_length (n : Nat) (fs : Phases) : (disjunction n fs).length = tupleCount n fs := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih => simp only [disjunction,tupleCount,PairProjection.disjoin_length,ih]

theorem tupleCount_bound (n : Nat) (fs : Phases) (m : Nat) (positive : 1 ≤ m)
    (counts : ∀ f ∈ fs, f.length ≤ m) : tupleCount n fs ≤ m^n := by
  induction n generalizing fs with
  | zero => exact le_rfl
  | succ n ih =>
    have first : (fs.headD ([[]] : CNF Nat)).length ≤ m := by
      cases fs with
      | nil => exact positive
      | cons f _ => exact counts f List.mem_cons_self
    have rest := ih fs.tail (fun f hf => counts f (List.mem_of_mem_tail hf))
    rw [tupleCount,pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul first rest

theorem testTuples_eq (n : Nat) (f : CNF Nat) (fs : Phases) (accumulated : Clause Nat) :
    testTuples n (f,fs,accumulated) = (disjunction n fs).all (fun r => refutes f (accumulated ++ r)) := by
  induction n generalizing fs accumulated with
  | zero => simp [testTuples,disjunction]
  | succ n ih =>
    rw [testTuples,disjunction]
    simp only [CrossingProjection.resolve,List.all_flatMap,List.all_map,Function.comp_def,ih,List.append_assoc]

theorem disjunction_eval (n : Nat) (fs : Phases) (enough : fs.length ≤ n) (a : Nat → Bool) :
    (disjunction n fs).eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  induction n generalizing fs with
  | zero =>
    have empty : fs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst fs
    simp [disjunction,CNF.eval_cons,Clause.eval_nil]
  | succ n ih =>
    cases fs with
    | nil => simp [disjunction,PairProjection.disjoin_eval,ih [] (by simp),CNF.eval_cons,Clause.eval_nil]
    | cons g gs =>
      have shorter : gs.length ≤ n := by simpa using enough
      rw [disjunction,PairProjection.disjoin_eval]
      simp [ih gs shorter]

def covers (p : Input) : Bool :=
  if p.2.length ≤ 4 ∧ (p.1.all fun r => decide (r.length ≤ 2)) = true then
    testTuples 4 (p.1,p.2,[])
  else false

theorem covers_spec (f : CNF Nat) (fs : Phases) (small : fs.length ≤ 4) (wide : ∀ r ∈ f, r.length ≤ 2) :
    covers (f,fs) = true ↔ ∀ a, f.eval a = true → ∃ g ∈ fs, g.eval a = true := by
  have checked : f.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (wide r hr))
  have same : covers (f,fs) = JointPivot.implies (f,disjunction 4 fs) := by
    simp only [covers,small,checked,and_self,ite_true,JointPivot.implies,testTuples_eq,
      List.nil_append,refutes]
  rw [same,JointPivot.implies_spec _ _ wide]
  simp only [disjunction_eval _ _ small]

theorem covers_sound {p : Input} (h : covers p = true) :
    ∀ a, p.1.eval a = true → ∃ g ∈ p.2, g.eval a = true := by
  unfold covers at h
  split at h
  · rename_i conditions
    have wide : ∀ r ∈ p.1, r.length ≤ 2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp conditions.2 r hr)
    exact (covers_spec _ _ conditions.1 wide).mp (by simpa [covers,conditions] using h)
  · contradiction

private abbrev encRow := BatchBinary.encRow
private abbrev encPhases := encList encCNF
private abbrev encInput := encPair encCNF encPhases
private abbrev encQuery := encPair encCNF (encPair encPhases encRow)

theorem testTuples_poly (n : Nat) : ComputableInPolyTime (testTuples n) encQuery encBool := by
  let base := fst encCNF (encPair encPhases encRow)
  let remaining := (snd encCNF (encPair encPhases encRow)).fst'
  let pre := (snd encCNF (encPair encPhases encRow)).snd'
  induction n with
  | zero =>
    exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (listAppend' base (assumptions_poly.comp pre)))
  | succ n ih =>
    let state := fst encQuery encRow
    let row := snd encQuery encRow
    let advance := (base.comp state).prod
      (((tail (encA := encCNF)).comp (remaining.comp state)).prod (listAppend' (pre.comp state) row))
    exact allWithInput (test := fun (p : Query) r => testTuples n (p.1,p.2.1.tail,p.2.2 ++ r))
      ((headD (encA := encCNF) (encL := encPhases) ([[]] : CNF Nat)).comp remaining) (ih.comp advance)

theorem covers_poly : ComputableInPolyTime covers encInput encBool := by
  let f := fst encCNF encPhases
  let fs := snd encCNF encPhases
  have width := (computableInPolyTime_all_length_le 2).comp f
  have count := unary_le' ((length_list encCNF).comp fs) (const (encOut := encUnary) 4)
  have scan := (testTuples_poly 4).comp (f.prod (fs.prod (const [])))
  apply ((bool_and' count width).ite scan (const false)).of_enc_eq
  intro p
  simp only [covers,Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]

end CanonicalResidual.JointPhaseCover

#print axioms CanonicalResidual.JointPhaseCover.covers_spec
#print axioms CanonicalResidual.JointPhaseCover.covers_sound
#print axioms CanonicalResidual.JointPhaseCover.covers_poly
#print axioms CanonicalResidual.JointPhaseCover.tupleCount_bound
