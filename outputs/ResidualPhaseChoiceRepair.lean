import ResidualPhaseChoiceLift

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed)
open BinaryAffine (Lit)

abbrev Move := Choice × Choice

def image (rel : Relation) (target : Choice) (d : Domain) (x : Lit) : Lit :=
  if allowed rel target (offer d x) then x
  else (d.1.find? (fun y => allowed rel target (offer d y))).getD x

def move (rel : Relation) (target : Choice) (d : Domain) (x : Lit) : Move :=
  (offer d x,offer d (image rel target d x))

def moves (rel : Relation) (target : Choice) (rows : List Domain) : List Move :=
  rows.flatMap fun d => d.1.map (move rel target d)

def pairTest (rel : Relation) (a b : Move) : Bool :=
  if a.1.1 != b.1.1 && allowed rel a.1 b.1 then allowed rel a.2 b.2 else true

def validates (before : Relation) (target : Choice) (after : State) : Bool :=
  let all := moves before target after.1
  all.all (fun m => allowed before target m.2) &&
    all.all (fun m => all.all (pairTest after.2 m))

def eligible (s : State) (r : Domain) : Bool :=
  let projected := ChoiceHelly.project s r
  r.1.any fun z => validates s.2 (offer r z) projected

def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (ChoiceHelly.project s)
def sweep (s : State) : State := advance^[s.1.length] s
def run (table : CNF Nat) (rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true
  else ChoicePair.decideResidual (sweep (ChoicePair.start table rows))
def attempt (f : CNF Nat) : Option Bool :=
  run (BinaryAffine.setup f).2 (ChoicePath.remaining f)
def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ChoiceHelly.refute f)

theorem image_mem {rel : Relation} {target : Choice} {d : Domain} {x : Lit} (used : x ∈ d.1) :
    image rel target d x ∈ d.1 := by
  unfold image
  split
  · exact used
  · cases chosen : d.1.find? (fun y => allowed rel target (offer d y)) with
    | none => exact used
    | some a => exact List.mem_of_find?_eq_some chosen

theorem move_mem {rel : Relation} {target : Choice} {rows : List Domain} {d : Domain} {x : Lit}
    (hd : d ∈ rows) (hx : x ∈ d.1) : move rel target d x ∈ moves rel target rows :=
  List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem hx⟩

theorem advance_decreases {s : State} (progress : ¬ (ChoicePair.emptyDomain s = true ∨ pick s = none)) :
    (advance s).1.length < s.1.length := by
  have noEmpty : ChoicePair.emptyDomain s ≠ true := fun h => progress (Or.inl h)
  cases found : pick s with
  | none => exact (progress (Or.inr found)).elim
  | some r =>
    rw [advance,ite_eq_right noEmpty,found]
    exact ChoiceHelly.project_length (List.mem_of_find?_eq_some found)

theorem sweep_terminal (s : State) : ChoicePair.emptyDomain (sweep s) = true ∨ pick (sweep s) = none := by
  have stable {t : State} (h : ChoicePair.emptyDomain t = true ∨ pick t = none) (n : Nat) :
      advance^[n] t = t := by
    have one : advance t = t := by
      rcases h with empty | none
      · simp only [advance,empty,ite_true]
      · simp [advance,none]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  have limit (n : Nat) (t : State) (enough : t.1.length ≤ n) :
      ChoicePair.emptyDomain (advance^[n] t) = true ∨ pick (advance^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have nil : t.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      exact Or.inr (by simp [pick,nil])
    | succ n ih =>
      by_cases fixed : ChoicePair.emptyDomain t = true ∨ pick t = none
      · rwa [stable fixed]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have small := advance_decreases fixed; omega)
  exact limit _ _ le_rfl

end CanonicalResidual.ProjectionWidth.ChoiceRepair

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.sweep_terminal
