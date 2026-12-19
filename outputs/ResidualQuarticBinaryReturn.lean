import ResidualFourLiteralReturnNative
import ResidualPhaseRelativeBorderClauseRefutationNative
import ResidualNAEGuardClosureNative

/-! A pair of falsified literals turns an entire layer of shared quartic rows into one binary query. -/
namespace CanonicalResidual.FourLiteralReturn.BinaryReturn

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.LiteralSelector.NAEMotif (neg)

set_option maxHeartbeats 1200000

abbrev Lit := Literal Nat
abbrev Pair := Lit × Lit

def buffer (f : CNF Nat) : CNF Nat := f ++ quartic f

theorem buffer_eval (f : CNF Nat) (a : Nat → Bool) : (buffer f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,buffer,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun yes => ⟨yes,(CNF.eval_eq_true_iff ..).mpr fun r hr => quartic_sound hr yes⟩⟩

def candidates (f : CNF Nat) : List Pair :=
  let ls := LiteralSelector.alternatives f
  ls.flatMap fun x => (ls.filter (fun y => decide (x.1 < y.1))).map fun y => (x,y)

theorem mem_candidates {f : CNF Nat} {e : Pair} :
    e ∈ candidates f ↔ e.1.1 ∈ f.distinctVars ∧ e.2.1 ∈ f.distinctVars ∧ e.1.1 < e.2.1 := by
  constructor
  · intro h
    obtain ⟨x,hx,used⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp used
    obtain ⟨seen,order⟩ := List.mem_filter.mp hy
    exact ⟨ConsequenceClosure.signedNames_mem.mp hx,ConsequenceClosure.signedNames_mem.mp seen,
      of_decide_eq_true order⟩
  · rintro ⟨left,right,order⟩
    exact List.mem_flatMap.mpr ⟨_,ConsequenceClosure.signedNames_mem.mpr left,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨ConsequenceClosure.signedNames_mem.mpr right,decide_eq_true order⟩,rfl⟩⟩

def denial (e : Pair) : Clause Nat := [neg e.1,neg e.2]

def board (f : CNF Nat) (e : Pair) : CNF Nat := HornHull.binaryPart (f.restrictList (denial e))

def rejects (f : CNF Nat) (e : Pair) : Bool := ClauseRefutation.refutes f (denial e)

theorem rejects_iff (f : CNF Nat) (e : Pair) :
    rejects f e = true ↔ ¬ (board f e).Satisfiable := by
  have exactAnswer := (TwoSAT.solve_eq_true_iff (board f e)).trans (and_iff_right (Obstruction.binary_width _))
  change (!TwoSAT.solve (board f e)) = true ↔ _
  cases h : TwoSAT.solve (board f e)
  · simp [exactAnswer.symm,h]
  · simp [exactAnswer.symm,h]

theorem rejects_entails {f : CNF Nat} {e : Pair} (tested : rejects f e = true)
    {a : Nat → Bool} (model : f.eval a = true) : Clause.eval a [e.1,e.2] = true := by
  apply Bool.eq_true_of_not_eq_false
  intro falsePair
  apply ClauseRefutation.refutes_sound tested model
  intro l used
  simp only [denial,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact (Clause.eval_eq_false_iff ..).mp falsePair e.1 (by simp)
  · exact (Clause.eval_eq_false_iff ..).mp falsePair e.2 (by simp)

def learned (f : CNF Nat) : CNF Nat :=
  let data := buffer f
  ((candidates f).filter (rejects data)).map fun e => [e.1,e.2]

theorem learned_pair {f : CNF Nat} {e : Pair} (inPool : e ∈ candidates f)
    (confirmed : rejects (buffer f) e = true) :
    [e.1,e.2] ∈ learned f :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨inPool,confirmed⟩)

theorem learned_width (f : CNF Nat) : ∀ r ∈ learned f,r.length = 2 := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem learned_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (learned f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact rejects_entails (List.mem_filter.mp hc).2 ((buffer_eval f a).trans model)

def prepare (f : CNF Nat) : CNF Nat := f ++ learned f

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,prepare,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,learned_entails h⟩⟩

def frame (f : CNF Nat) : CNF Nat := HornHull.binaryPart f ++ learned f

theorem frame_width (f : CNF Nat) : ∀ r ∈ frame f,r.length ≤ 2 := by
  intro r hr
  exact (List.mem_append.mp hr).elim (Obstruction.binary_width f r) (fun h => (learned_width f r h).le)

theorem frame_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (frame f).eval a = true := by
  rw [frame,CNF.eval_append,Bool.and_eq_true]
  exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1),learned_entails model⟩

def reject (f : CNF Nat) : Bool := !TwoSAT.solve (frame f)

theorem reject_iff (f : CNF Nat) : reject f = true ↔ ¬ (frame f).Satisfiable := by
  have exactAnswer := (TwoSAT.solve_eq_true_iff (frame f)).trans (and_iff_right (frame_width f))
  unfold reject
  cases h : TwoSAT.solve (frame f)
  · simp [exactAnswer.symm,h]
  · simp [exactAnswer.symm,h]

theorem reject_sound {f : CNF Nat} (no : reject f = true) : ¬ f.Satisfiable :=
  fun ⟨a,model⟩ => (reject_iff f).mp no ⟨a,frame_entails model⟩

def solve (f : CNF Nat) : Option Bool :=
  if reject f then some false else LiteralSelector.NAEGuardQuotient.Closure.solve f

theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : reject f
  · exact LiteralSelector.NAEGuardQuotient.Closure.solve_exact (by simpa [solve,h] using found)
  · have verdict : b = false := by simpa [solve,h] using found.symm
    simp [verdict,reject_sound h]

/-! The two negative diagonals and four positive sides are a common binary subproblem. -/
theorem rectangle (x y z w : Bool)
    (xy : (x || y) = true) (zw : (z || w) = true)
    (xz : (x || z) = true) (yw : (y || w) = true)
    (xw : (!x || !w) = true) (yz : (!y || !z) = true) : False := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end CanonicalResidual.FourLiteralReturn.BinaryReturn
