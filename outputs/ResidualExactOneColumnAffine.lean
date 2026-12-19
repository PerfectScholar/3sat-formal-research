import ResidualExactOneColumnQuotient
import ResidualMonochromaticExactOneRecoveryNative
import ResidualAffineCollectiveFusionNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn)
open SemanticPivotFactor
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

local notation "Joint" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve
local notation "jointExact" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve_exact

set_option maxHeartbeats 1900000
set_option maxRecDepth 9500

def parity (r : Clause Nat) : Eqn := ⟨r.map Prod.fst,true⟩

def denyAll (r : Clause Nat) : Clause Nat := r.map fun l => (l.1,false)

def isTernary (r : Clause Nat) : Bool := r.length == 3

def mixed (f : CNF Nat) : AffineClauseVolume.Query :=
  (f.map parity,(f.filter isTernary).map denyAll)

theorem row_factor {r : Clause Nat} (pos : ∀ l ∈ r,l.2 = true) (small : r.length ≤ 3)
    (a : Nat → Bool) :
    r.evalOne a = true ↔ (parity r).Holds a ∧ (r.length = 3 → (denyAll r).eval a = true) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨u,us⟩⟩⟩⟩
  · simp [parity,AffineEquation.Holds]
  · have hx := pos x (by simp)
    simp [parity,Clause.evalOne,AffineEquation.Holds,Literal.eval,hx]
  · have hx := pos x (by simp)
    have hy := pos y (by simp)
    have short : ([x,y] : Clause Nat).length ≠ 3 := by simp
    simp only [short,false_implies,and_true,parity,Clause.evalOne,List.countP_cons,List.countP_nil,
      Literal.eval,hx,hy,beq_true,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    cases a x.1 <;> cases a y.1 <;> decide
  · have hx := pos x (by simp)
    have hy := pos y (by simp)
    have hz := pos z (by simp)
    simp only [parity,denyAll,Clause.evalOne,List.countP_cons,List.countP_nil,Literal.eval,hx,hy,hz,
      beq_true,Clause.eval_cons,Clause.eval_nil,AffineEquation.Holds,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    cases a x.1 <;> cases a y.1 <;> cases a z.1 <;> decide
  · simp only [List.length_cons] at small
    omega

theorem mixed_eval {f : CNF Nat} (sign : Positive f) (width : ∀ r ∈ f,r.length ≤ 3)
    (a : Nat → Bool) :
    f.evalOne a = true ↔ (mixed f).1.Holds a ∧ (mixed f).2.eval a = true := by
  rw [CNF.evalOne_eq_true_iff,AffineSystem.Holds,CNF.eval_eq_true_iff]
  constructor
  · intro model
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      exact ((row_factor (sign r hr) (width r hr) a).mp (model r hr)).1
    · intro d hd
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
      obtain ⟨used,ternary⟩ := List.mem_filter.mp hr
      exact ((row_factor (sign r used) (width r used) a).mp (model r used)).2 (beq_iff_eq.mp ternary)
  · rintro ⟨parities,denials⟩ r hr
    apply (row_factor (sign r hr) (width r hr) a).mpr
    refine ⟨parities _ (List.mem_map_of_mem hr),fun le => denials _ ?_⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr le⟩)

theorem mixed_sat {f : CNF Nat} (sign : Positive f) (width : ∀ r ∈ f,r.length ≤ 3) :
    AffineClauseVolume.Satisfiable (mixed f) ↔ f.OneSatisfiable :=
  exists_congr fun a => (mixed_eval sign width a).symm

theorem denials_count (f : CNF Nat) :
    (mixed (quotient f)).2.length = ((quotient f).filter isTernary).length :=
  List.length_map _

theorem denials_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    (mixed (quotient f)).2.length = (f.filter fun r => r.all (fun l => keep f l.1)).length := by
  have same : f.filter (fun r => isTernary (trim f r)) =
      f.filter (fun r => r.all (fun l => keep f l.1)) := by
    apply List.filter_congr
    intro r hr
    change ((trim f r).length == 3) = r.all (fun l => keep f l.1)
    rw [Bool.eq_iff_iff,beq_iff_eq,List.all_eq_true,← width r hr,trim,List.length_filter_eq_length_iff]
  rw [denials_count,quotient,List.filter_map,List.length_map]
  exact congrArg List.length same

def individuallyLive (q : AffineClauseVolume.Query) : Bool :=
  q.2.all fun r => AffineCollectiveFusion.clauseSAT (q.1,r)

theorem individuallyLive_necessary {q : AffineClauseVolume.Query} (model : AffineClauseVolume.Satisfiable q) :
    individuallyLive q = true := by
  obtain ⟨a,parity,clauses⟩ := model
  apply List.all_eq_true.mpr
  intro r hr
  exact (AffineCollectiveFusion.clauseSAT_exact (q.1,r)).mpr
    ⟨a,parity,(CNF.eval_eq_true_iff ..).mp clauses r hr⟩

def judgeQuery (q : AffineClauseVolume.Query) : Option Bool :=
  if q.2.isEmpty then some (XORSAT.solve q.1)
  else if individuallyLive q then Joint q
  else some false

theorem judgeQuery_exact {q : AffineClauseVolume.Query} {b : Bool} (hit : judgeQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases empty : q.2 = []
  · simp only [judgeQuery,List.isEmpty_iff,empty,ite_true,Option.some.injEq] at hit
    subst b
    rw [XORSAT.solve_eq_true_iff]
    simp [AffineClauseVolume.Satisfiable,XORSAT.Satisfiable,empty]
  · by_cases live : individuallyLive q = true
    · exact jointExact (by simpa only [judgeQuery,List.isEmpty_iff,ite_eq_right empty,ite_eq_left live] using hit)
    · have eq : false = b := by simpa [judgeQuery,empty,live] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun model => live (individuallyLive_necessary model))

def judge (f : CNF Nat) : Option Bool := judgeQuery (mixed (quotient f))

theorem judge_exact {f : CNF Nat} {b : Bool} (sign : Positive f) (unique : Distinct f)
    (width : ∀ r ∈ f,r.length ≤ 3) (hit : judge f = some b) : b = true ↔ f.OneSatisfiable :=
  (judgeQuery_exact hit).trans
    ((mixed_sat (quotient_positive sign) (quotient_width width)).trans (quotient_sat sign unique))

/-- The all-binary quotient is decided by the existing Gaussian solver. -/
theorem judge_binary (f : CNF Nat) (binary : ∀ r ∈ quotient f,r.length ≤ 2) :
    judge f = some (XORSAT.solve (mixed (quotient f)).1) := by
  have empty : (quotient f).filter isTernary = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,tail⟩ := List.mem_filter.mp hr
    have three : r.length = 3 := beq_iff_eq.mp tail
    have small := binary r used
    omega
  simp [judge,judgeQuery,mixed,empty]

def compactSolve (p : CNF Nat) : Option Bool :=
  (judge p).orElse (fun _ => ComponentReadout.solve (fromPositive p))

theorem compactSolve_exact {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : compactSolve p = some b) :
    b = true ↔ p.OneSatisfiable := by
  have input := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
  cases h : judge p with
  | none =>
    have ordinary := (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mpr ⟨input.1,input.2.1⟩
    have got : ComponentReadout.solve (fromPositive p) = some b := by simpa [compactSolve,h] using hit
    exact (ComponentReadout.solve_exact got).trans (exists_congr (fromPositive_exact ordinary))
  | some v =>
    have eq : v = b := by simpa [compactSolve,h] using hit
    subst v
    exact judge_exact ((OneSAT.positiveCheck_iff p).mp input.2.1) (fun r hr => (input.1 r hr).2)
      (fun r hr => (input.1 r hr).1.le) h

theorem compactSolve_retains {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true)
    (old : ComponentReadout.solve (fromPositive p) = some b) : compactSolve p = some b := by
  cases hit : judge p with
  | none => simpa [compactSolve,hit] using old
  | some bit =>
    have shape := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
    have plain := (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mpr ⟨shape.1,shape.2.1⟩
    have oldExact := (ComponentReadout.solve_exact old).trans (exists_congr (fromPositive_exact plain))
    have newExact := compactSolve_exact valid (show compactSolve p = some bit by simp [compactSolve,hit])
    have same : bit = b := Bool.eq_iff_iff.mpr (newExact.trans oldExact.symm)
    simp [compactSolve,hit,same]

def solveRecovered (f : CNF Nat) : Option Bool := (recoverPositive f).bind compactSolve

theorem solveRecovered_exact {f : CNF Nat} {b : Bool} (h : solveRecovered f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : recoverPositive f with
  | none => simp [solveRecovered,read] at h
  | some p =>
    exact (compactSolve_exact (recover_shape read) (by simpa [solveRecovered,read] using h)).trans
      (recover_sat read).symm

def solve (f : CNF Nat) : Option Bool :=
  (solveRecovered f).orElse (fun _ => solveJoint f)

theorem solve_exact {f : CNF Nat} {b : Bool} (width : ∀ r ∈ f,r.length ≤ 3)
    (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : solveRecovered f with
  | none => exact solveJoint_exact (by simpa [solve,h] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,h] using hit
    subst v
    exact (solveRecovered_exact h).trans (and_iff_right width).symm

attribute [local irreducible] toPositiveOneInExactThreeSATThree HardImage.image compactSolve in
theorem solve_image (f : CNF Nat) :
    solve (HardImage.image f) = compactSolve (toPositiveOneInExactThreeSATThree f) := by
  unfold solve solveRecovered
  rw [recover_image,HardImage.image_declines]
  cases ready : compactSolve (toPositiveOneInExactThreeSATThree f) <;> simp [ready]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient
