import ResidualFourChoiceJointRefutationSolve

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation.Tests

def firstColour : Choice := (false,false)
def secondColour : Choice := (false,true)
def thirdColour : Choice := (true,false)
def fourthColour : Choice := (true,true)

private def digit (n : Nat) : Choice := fromIndex ⟨n%4,Nat.mod_lt n (by decide)⟩

def paired (triangle : Bool) : Edges 7 := fun i j a b =>
  if i.val ≥ 4 ∧ i = j then a != fourthColour && b != fourthColour
  else if i = 0 ∧ 0 < j.val ∧ j.val < 4 then !(a == digit j.val && b == firstColour)
  else if 0 < i.val ∧ i.val < 4 ∧ j.val = i.val+3 then !(a == firstColour && b == thirdColour)
  else if 4 ≤ i.val ∧ i.val < j.val then
    if triangle || j.val == i.val+1 then a != b else true
  else true

def pivot : Tag 7 := (0,firstColour)
def pins : List (Tag 7) := [pivot,(1,firstColour),(2,firstColour),(3,firstColour)]

def pathModel (i : Fin 7) : Choice := if i = 5 then secondColour else firstColour

theorem path_model : ∀ i j, paired false i j (pathModel i) (pathModel j) = true := by decide +kernel

theorem path_pins : ∀ t ∈ pins, pathModel t.1 = t.2 := by
  intro t used
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> decide +kernel

theorem local_check_survives (triangle : Bool) :
    obstructs (paired triangle) (initial (paired triangle)) pivot
      (options (initial (paired triangle)) pivot) true = true := by
  cases triangle <;> decide +kernel

theorem stricter_key {n : Nat} (edges : Edges n) (live pins : List (Tag n)) (pin : Tag n) :
    condition edges live (pin::pins) ⊆ condition edges live pins := by
  intro t used
  have source := List.mem_filter.mp used
  exact List.mem_filter.mpr ⟨source.1,List.all_eq_true.mpr fun u hu =>
    List.all_eq_true.mp source.2 u (List.mem_cons_of_mem _ hu)⟩

def triangleProbe : Bool × Bool × Nat × Nat :=
  let edges := paired true
  let live := initial edges
  let step := certify edges live pivot []
  let stricter := condition edges live ((4,firstColour)::pins)
  let next := refute edges stricter step.2
  (step.1,hit step.2 stricter,step.2.length,next.2.length)

def pathProbe : Bool × Nat :=
  let edges := paired false
  let step := certify edges (initial edges) pivot []
  (step.1,step.2.length)

def wheel : Edges 6 := fun i j a b =>
  if i = j then a != fourthColour && b != fourthColour
  else if i = 0 || j = 0 || j.val == i.val+1 || i.val == j.val+1 ||
      (i == 1 && j == 5) || (i == 5 && j == 1) then a != b
  else true

-- Fixing the wheel centre turns the five-cycle into a two-colour odd cycle.
def wheelProbe : Bool × Bool :=
  let live := initial wheel
  let old : Tag 6 := (0,firstColour)
  (drops wheel live old,(certify wheel live old []).1)

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation.Tests
