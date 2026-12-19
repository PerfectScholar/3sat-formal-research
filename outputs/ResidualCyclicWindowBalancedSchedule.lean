import ResidualCyclicWindowBalancedSplitCost

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
  (branchAnswer)

abbrev Reply := Option Bool
abbrev Gate := Option Nat
abbrev Instruction := Formula ⊕ (Reply ⊕ Gate)
abbrev Code := List Instruction

def visit (f : Formula) : Instruction := .inl f
def result (r : Reply) : Instruction := .inr (.inl r)
def gather (n : Nat) : Instruction := .inr (.inr (some n))
def either : Instruction := .inr (.inr none)

def emitPhase : Phase → Code
  | none => [result (some false)]
  | some fs => gather fs.length :: fs.map visit

def emitPlan (p : Plan) : Code := either :: (emitPhase p.1 ++ emitPhase p.2)

def expand (d : Nat) : Instruction → Code
  | .inl f => (step d f).elim (fun r => [result r]) emitPlan
  | .inr op => [.inr op]

def round (d : Nat) (code : Code) : Code := code.flatMap (expand d)

def applyGate (op : Gate) (s : List Reply) : List Reply :=
  op.elim
    (branchAnswer (s.headD none,s.tail.headD none) :: s.drop 2)
    (fun n => meet (s.take n) :: s.drop n)

def pulse (test : Formula → Reply) : Instruction → List Reply → List Reply
  | .inl f, s => test f :: s
  | .inr (.inl r), s => r :: s
  | .inr (.inr op), s => applyGate op s

def stack (test : Formula → Reply) (code : Code) (tail : List Reply) : List Reply :=
  code.foldr (pulse test) tail

private theorem visit_stack (test : Formula → Reply) (fs : List Formula) (tail : List Reply) :
    stack test (fs.map visit) tail = fs.map test ++ tail := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change test f :: stack test (fs.map visit) tail = _
    rw [ih]
    rfl

theorem phase_stack (test : Formula → Reply) (p : Phase) (tail : List Reply) :
    stack test (emitPhase p) tail = phaseAnswer test p :: tail := by
  cases p with
  | none => rfl
  | some fs =>
    change applyGate (some fs.length) (stack test (fs.map visit) tail) = _
    rw [visit_stack]
    have len : fs.length = (fs.map test).length := (List.length_map _).symm
    simp only [applyGate,Option.elim_some,len,List.take_left,List.drop_left,phaseAnswer]

private theorem plan_stack (test : Formula → Reply) (p : Plan) (tail : List Reply) :
    stack test (emitPlan p) tail =
      branchAnswer (phaseAnswer test p.1,phaseAnswer test p.2) :: tail := by
  change applyGate none (stack test (emitPhase p.1 ++ emitPhase p.2) tail) = _
  rw [stack,List.foldr_append]
  change applyGate none (stack test (emitPhase p.1) (stack test (emitPhase p.2) tail)) = _
  rw [phase_stack,phase_stack]
  rfl

private theorem expand_stack (d k : Nat) (t : Instruction) (tail : List Reply) :
    stack (run d k) (expand d t) tail = pulse (run d (k+1)) t tail := by
  cases t with
  | inr op => cases op <;> rfl
  | inl f =>
    cases acted : step d f with
    | inl r => simp [expand,acted,stack,result,pulse,run]
    | inr p =>
      simp only [expand,acted,Sum.elim_inr,plan_stack,pulse,run]

theorem round_stack (d k : Nat) (c : Code) (tail : List Reply) :
    stack (run d k) (round d c) tail = stack (run d (k+1)) c tail := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    change stack (run d k) (expand d t ++ round d ts) tail = _
    rw [stack,List.foldr_append]
    change stack (run d k) (expand d t) (stack (run d k) (round d ts) tail) = _
    rw [expand_stack,ih]
    rfl

theorem iterate_stack (d count k : Nat) (c : Code) (tail : List Reply) :
    stack (run d k) ((round d)^[count] c) tail = stack (run d (k+count)) c tail := by
  induction count generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply,ih,round_stack,Nat.add_assoc]

def program (d : Nat) (f : Formula) : Code := (round d)^[f.numVars+1] (emitPhase (phase f))

def execute (d : Nat) (f : Formula) : Reply :=
  (stack (fun _ => none) (program d f) []).headD none

theorem execute_agrees (d : Nat) (f : Formula) : execute d f = solve d f := by
  change (stack (run d 0) ((round d)^[f.numVars+1] (emitPhase (phase f))) []).headD none = _
  rw [iterate_stack,Nat.zero_add,phase_stack]
  rfl

def wireExecute (d : Nat) (q : CopyQuery) : Reply :=
  if wireDistinct q then execute d (wireQuotient q) else none

theorem wireExecute_agrees (d : Nat) (q : CopyQuery) : wireExecute d q = wireSolve d q := by
  simp only [wireExecute,wireSolve,execute_agrees]

theorem wireExecute_exact {d : Nat} {q : CopyQuery} {b : Bool} (known : wireExecute d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable :=
  wireSolve_exact ((wireExecute_agrees d q).symm ▸ known)

#print axioms round_stack
#print axioms execute_agrees
#print axioms wireExecute_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule
