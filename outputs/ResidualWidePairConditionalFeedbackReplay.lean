import ResidualWidePairConditionalFeedback
import ResidualWidePairConditionalCapacityGuardProof

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.Replay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (denial)
open CachedDenials (viable)
open ConditionalCapacity.Replay (twoGuards raw_guard_relation)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16500

def lift (l : Literal Nat) : Literal Nat :=
  if l.1 == 12 then (26,l.2) else if l.1 == 13 then (13,!l.2) else (l.1+14,l.2)

def right : CNF Nat := twoGuards.map (List.map lift)

def input : CNF Nat := twoGuards ++ right

def first : Clause Nat := [(12,true),(13,true)]
def goal : Clause Nat := [(12,true),(26,true)]

private def view (a : Nat → Bool) (v : Nat) : Bool :=
  if v == 12 then a 26 else if v == 13 then !a 13 else a (v+14)

private theorem literal_eval (a : Nat → Bool) (l : Literal Nat) : (lift l).eval a = l.eval (view a) := by
  obtain ⟨v,b⟩ := l
  by_cases y : v = 12
  · subst v
    rfl
  · by_cases z : v = 13
    · subst v
      cases b <;> cases h : a 13 <;> simp [lift,view,Literal.eval,h]
    · simp [lift,view,Literal.eval,y,z]

private theorem row_eval (a : Nat → Bool) (r : Clause Nat) : Clause.eval a (r.map lift) = r.eval (view a) := by
  induction r with
  | nil => rfl
  | cons l tail ih => simp only [List.map_cons,Clause.eval_cons,literal_eval,ih]

private theorem right_eval (a : Nat → Bool) (f : CNF Nat) : CNF.eval a (f.map (List.map lift)) = f.eval (view a) := by
  induction f with
  | nil => rfl
  | cons r tail ih => simp only [List.map_cons,CNF.eval_cons,row_eval,ih]

theorem relay_consequences {a : Nat → Bool} (model : input.eval a = true) :
    first.eval a = true ∧ goal.eval a = true := by
  unfold input at model
  rw [CNF.eval_append,Bool.and_eq_true] at model
  have l := (raw_guard_relation (a 12) (a 13)).mp ⟨a,model.1,rfl,rfl⟩
  have rightModel : twoGuards.eval (view a) = true := (right_eval a twoGuards).symm.trans model.2
  have r := (raw_guard_relation (a 26) (!a 13)).mp ⟨view a,rightModel,rfl,rfl⟩
  constructor
  · simpa [first,Clause.eval,Literal.eval] using l
  · have composition : (a 12 || a 26) = true := by
      cases h : a 13 with
      | false =>
        have y : a 12 = true := by simpa [h] using l
        simp [y]
      | true =>
        have w : a 26 = true := by simpa [h] using r
        simp [w]
    simpa [goal,Clause.eval,Literal.eval] using composition

theorem relay_sat : input.Satisfiable := by
  refine ⟨fun i => [0,3,7,11,12,14,19,21,24].contains i,?_⟩
  decide +kernel

theorem relay_unit :
    (13,true) ∈ sourceUnits ((input ++ [first]).restrictList (denial goal)) := by
  have h1 : [(13,true)] ∈ (input ++ [first]).restrict 12 false :=
    CNF.mem_restrict.mpr ⟨first,List.mem_append_right _ (by simp),by decide,rfl⟩
  have h2 : [(13,true)] ∈ ((input ++ [first]).restrict 12 false).restrict 26 false :=
    CNF.mem_restrict.mpr ⟨[(13,true)],h1,by decide,rfl⟩
  apply List.mem_map.mpr
  exact ⟨[(13,true)],List.mem_filter.mpr ⟨h2,rfl⟩,rfl⟩

def control : Problem := (input,[first,goal])

def verify : IO Unit := do
  let pBefore := Capacity.inspect (residual input first)
  let qBefore := Capacity.inspect (residual input goal)
  let withFirst := augmented control [first]
  let qAfter := Capacity.inspect (residual withFirst goal)
  if pBefore != some false || qBefore != none || qAfter != some false then
    throw (IO.userError s!"Unexpected capacity replies: {repr (pBefore,qBefore,qAfter)}")
  if !viable (GuardImplicationTable.build (base input)) goal ||
      !viable (GuardImplicationTable.build (base withFirst)) goal then
    throw (IO.userError "The relay was short-circuited by the binary frame")
  let r1 := atRound control 1
  let r2 := step control r1
  if r1 != [first] || r2 != [first,goal] || step control r2 != r2 || close control != r2 then
    throw (IO.userError s!"Feedback sequence disagrees: {repr (r1,r2)}")
  IO.println s!"Relay: first probe {repr pBefore}; target before {repr qBefore}; target after {repr qAfter}; binary check stays viable"
  IO.println s!"Two-key catalogue: {repr r1} then {repr r2}; actual bounded close and one extra step agree"

#eval verify

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.Replay
