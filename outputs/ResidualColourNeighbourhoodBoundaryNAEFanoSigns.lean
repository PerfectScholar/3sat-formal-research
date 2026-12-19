import ResidualColourNeighbourhoodBoundaryNAEFanoClosure
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoSigns

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

abbrev Ports := Fin 3 → Bool
abbrev Interior := Fin 4 → Bool
abbrev Signs := Fin 3 → Fin 4 → Bool
abbrev Edge := Fin 3 × Fin 4 × Fin 4

/-- The three boundary points label the three perfect matchings on the private vertices. -/
def edges : List Edge := [(0,0,1),(0,2,3),(1,0,2),(1,1,3),(2,0,3),(2,1,2)]

/-- The signs are written relative to the boundary literal of each row. -/
def fit (s : Signs) (a : Ports) (b : Interior) : Bool :=
  edges.all fun (p,u,v) => (a p != (b u ^^ s p u)) || (a p != (b v ^^ s p v))

def portShift (s : Signs) (p : Fin 3) : Bool := s p 0 ^^ s 0 0
def portCoordinates (s : Signs) (a : Ports) : Ports := fun p => a p ^^ portShift s p
def innerCoordinates (s : Signs) (b : Interior) : Interior := fun i => b i ^^ s 0 i
def normalized (s : Signs) (p : Fin 3) (i : Fin 4) : Bool := (s p i ^^ portShift s p) ^^ s 0 i

def switch (s : Signs) (port : Ports) (inner : Interior) : Signs :=
  fun p i => (s p i ^^ port p) ^^ inner i

private theorem rectangle_switch : ∀ a b c d p q u v : Bool,
    ((((a ^^ p) ^^ u) ^^ (((b ^^ p) ^^ v) ^^ ((d ^^ q) ^^ v))) ^^ ((c ^^ q) ^^ u)) =
      ((a ^^ (b ^^ d)) ^^ c) := by decide

theorem switch_invariant (s : Signs) (port : Ports) (inner : Interior) :
    normalized (switch s port inner) = normalized s := by
  funext p i
  exact rectangle_switch (s p i) (s p 0) (s 0 i) (s 0 0) (port p) (port 0) (inner i) (inner 0)

private theorem align_switch : ∀ a b p q u v : Bool,
    ((a ^^ p) ^^ u) = ((b ^^ q) ^^ v) → b = ((a ^^ (p ^^ q)) ^^ (u ^^ v)) := by decide

theorem switch_complete (s t : Signs) :
    normalized s = normalized t ↔ ∃ port : Ports, ∃ inner : Interior, t = switch s port inner := by
  constructor
  · intro same
    refine ⟨fun p => portShift s p ^^ portShift t p,fun i => s 0 i ^^ t 0 i,?_⟩
    funext p i
    exact align_switch (s p i) (t p i) (portShift s p) (portShift t p) (s 0 i) (t 0 i)
      (congrFun (congrFun same p) i)
  · rintro ⟨p,i,rfl⟩
    exact (switch_invariant s p i).symm

def code (s : Signs) (i : Fin 6) : Bool :=
  normalized s ⟨i.val / 3 + 1, by have := i.isLt; omega⟩ ⟨i.val % 3 + 1, by omega⟩

def representative (c : Fin 6 → Bool) (p : Fin 3) (i : Fin 4) : Bool :=
  if hp : p.val = 0 then false else
  if hi : i.val = 0 then false else
    c ⟨3 * (p.val - 1) + (i.val - 1), by have := p.isLt; have := i.isLt; omega⟩

private theorem gauge_literal : ∀ a b s x y : Bool,
    ((a ^^ x) != ((b ^^ y) ^^ ((s ^^ x) ^^ y))) = (a != (b ^^ s)) := by decide

theorem fit_normalized (s : Signs) (a : Ports) (b : Interior) :
    fit (normalized s) (portCoordinates s a) (innerCoordinates s b) = fit s a b := by
  unfold fit
  congr 1
  funext e
  rcases e with ⟨p,u,v⟩
  simp only [portCoordinates,innerCoordinates,normalized,gauge_literal]

theorem representative_exact (s : Signs) : representative (code s) = normalized s := by
  funext p i
  fin_cases p <;> fin_cases i <;>
    simp [representative,code,normalized,portShift,Fin.reduceFinMk]

theorem finite_classification : ∀ (c : Fin 6 → Bool) (a : Ports),
    (∃ b : Interior, fit (representative c) a b = true) ↔
      (∃ i, c i = true) ∨ (a 0 = a 1 ∧ a 0 = a 2) := by
  decide +kernel

def hasSyndrome (s : Signs) : Bool := (List.finRange 6).any (code s)

theorem projection (s : Signs) (a : Ports) :
    (∃ b : Interior, fit s a b = true) ↔ hasSyndrome s = true ∨
      (portCoordinates s a 0 = portCoordinates s a 1 ∧
       portCoordinates s a 0 = portCoordinates s a 2) := by
  have coord : ∀ b : Interior, innerCoordinates s (innerCoordinates s b) = b := by
    intro b
    funext i
    change ((b i ^^ s 0 i) ^^ s 0 i) = b i
    cases b i <;> cases s 0 i <;> rfl
  have move : (∃ b : Interior, fit s a b = true) ↔
      ∃ b : Interior, fit (normalized s) (portCoordinates s a) b = true := by
    constructor
    · rintro ⟨b,works⟩
      exact ⟨innerCoordinates s b,(fit_normalized s a b).trans works⟩
    · rintro ⟨b,works⟩
      refine ⟨innerCoordinates s b,?_⟩
      rw [← fit_normalized s a,coord]
      exact works
  rw [move,← representative_exact s,finite_classification]
  simp [hasSyndrome,List.any_eq_true]

theorem projection_avoids_port_test_iff (s : Signs) :
    (∀ a : Ports, ∃ b : Interior, fit s a b = true) ↔ hasSyndrome s = true := by
  constructor
  · intro all
    let a : Ports := fun p => (p == 1) ^^ portShift s p
    have unequal : portCoordinates s a 0 ≠ portCoordinates s a 1 := by
      simp [portCoordinates,a]
    exact ((projection s a).mp (all a)).resolve_right (fun h => unequal h.1)
  · exact fun good a => (projection s a).mpr (.inl good)

#print axioms fit_normalized
#print axioms switch_invariant
#print axioms switch_complete
#print axioms representative_exact
#print axioms finite_classification
#print axioms projection
#print axioms projection_avoids_port_test_iff

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoSigns
