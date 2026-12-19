import ResidualColourNeighbourhoodBoundaryNAEGraphRecovery
import ResidualColourNeighbourhoodBoundaryNAEGraphStall
import ResidualTwoTerminalNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

open Cslib.Logic.PL
open Cslib.Complexity (TwoSAT)
open ColourApexFold (Graph Colourable adjacent)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def paired (f : CNF Nat) : CNF Nat := f ++ f.map (List.map flip)

private theorem eval_flipped (a : Nat → Bool) (r : Clause Nat) :
    Clause.eval a (r.map flip) = r.eval (fun v => !(a v)) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨x,b⟩ := l
    cases b <;> cases hv : a x <;> simp [Clause.eval_cons,Literal.eval,flip,hv,ih]

theorem paired_eval (f : CNF Nat) (a : Nat → Bool) :
    (paired f).eval a = f.evalNAE a := by
  have rest : ∀ rows : CNF Nat, CNF.eval a (rows.map (List.map flip)) = rows.eval (fun v => !(a v)) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons r rows ih => simp [CNF.eval_cons,eval_flipped,ih]
  rw [paired,CNF.eval_append,rest]
  rfl

def shares (f : CNF Nat) (v : Nat) : Bool := f.all (fun r => r.any (fun l => l.1 == v))

def pivot (f : CNF Nat) : Option Nat := ((f.headD []).map Prod.fst).find? (shares f)

def binaryRemainder (f : CNF Nat) (v : Nat) : CNF Nat := (paired f).restrict v true

theorem pivot_found_of_common {f : CNF Nat} (nonempty : f ≠ []) {v : Nat}
    (common : shares f v = true) : ∃ p, pivot f = some p := by
  cases f with
  | nil => exact (nonempty rfl).elim
  | cons head tail =>
    have occurs := List.all_eq_true.mp common head List.mem_cons_self
    obtain ⟨l,inHead,eq⟩ := List.any_eq_true.mp occurs
    have listed : v ∈ head.map Prod.fst := List.mem_map.mpr ⟨l,inHead,beq_iff_eq.mp eq⟩
    cases found : pivot (head::tail) with
    | none => exact ((List.find?_eq_none.mp found _ listed) common).elim
    | some p => exact ⟨p,rfl⟩

theorem binary_remainder_width {f : CNF Nat} (width : f.IsExactThreeDistinct) {v : Nat}
    (common : shares f v = true) : ∀ r ∈ binaryRemainder f v, r.length ≤ 2 := by
  have shows (r : Clause Nat) (used : r ∈ paired f) : r.length = 3 ∧ ∃ l ∈ r, l.1 = v := by
    have source (s : Clause Nat) (live : s ∈ f) : s.length = 3 ∧ ∃ l ∈ s, l.1 = v := by
      have occurs := List.all_eq_true.mp common s live
      refine ⟨(width s live).1,?_⟩
      simp only [List.any_eq_true,beq_iff_eq] at occurs
      exact occurs
    rcases List.mem_append.mp used with original | twin
    · exact source r original
    obtain ⟨s,live,rfl⟩ := List.mem_map.mp twin
    obtain ⟨len,l,hl,atV⟩ := source s live
    exact ⟨by simpa using len,flip l,List.mem_map_of_mem hl,atV⟩
  intro r hr
  obtain ⟨s,used,away,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨len,⟨⟨u,b⟩,inside,eq⟩⟩ := shows s used
  change u = v at eq
  subst u
  have negative : (v,false) ∈ s := by
    cases b
    · exact inside
    · exact (away inside).elim
  have shrinks : (s.filter fun l => decide (l ≠ (v,!true))).length < s.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨(v,false),negative,by simp⟩
  omega

theorem binary_remainder_exact (f : CNF Nat) (v : Nat) :
    (binaryRemainder f v).Satisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [binaryRemainder,CNF.eval_restrict,paired_eval] at model
    exact ⟨Function.update a v true,model⟩
  · rintro ⟨a,model⟩
    let b := if a v then a else fun x => !(a x)
    have pin : b v = true := by cases h : a v <;> simp [b,h]
    have still : f.evalNAE b = true := by
      cases h : a v
      · simpa [b,h,CNF.evalNAE,Bool.and_comm] using model
      · simpa [b,h] using model
    refine ⟨b,?_⟩
    rw [binaryRemainder,CNF.eval_restrict,← pin,Function.update_eq_self,paired_eval]
    exact still.trans pin.symm

def solveSource (f : CNF Nat) : Option Bool :=
  if f.isEmpty then some true else (pivot f).map (fun v => TwoSAT.solve (binaryRemainder f v))

theorem solve_source_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) {b : Bool}
    (hit : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases f with
  | nil =>
    have val : true = b := Option.some.inj hit
    exact iff_of_true val.symm ⟨fun _ => false,rfl⟩
  | cons head tail =>
    let f := head :: tail
    have hit : (pivot f).map (fun v => TwoSAT.solve (binaryRemainder f v)) = some b := hit
    obtain ⟨v,found,value⟩ := Option.map_eq_some_iff.mp hit
    have common : shares f v = true := List.find?_some found
    rw [← value,TwoSAT.solve_eq_true_iff,and_iff_right (binary_remainder_width width common),
      binary_remainder_exact]

theorem solve_source_decides_of_common {f : CNF Nat} {v : Nat} (common : shares f v = true) :
    ∃ answer, solveSource f = some answer := by
  by_cases empty : f = []
  · subst f
    exact ⟨true,rfl⟩
  · obtain ⟨p,found⟩ := pivot_found_of_common empty common
    have live : f.isEmpty ≠ true := fun h => empty (List.isEmpty_iff.mp h)
    exact ⟨TwoSAT.solve (binaryRemainder f p),by simp [solveSource,live,found]⟩

def solveGraph (g : Graph) : Option Bool := (recover g).bind solveSource

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨f,read,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_source_exact (recover_exact.mp read).1 answer).trans (recovered_colour_iff read).symm

theorem solve_graph_decides_of_common {g : Graph} {f : CNF Nat} (read : recover g = some f)
    {v : Nat} (common : shares f v = true) : ∃ answer, solveGraph g = some answer := by
  obtain ⟨answer,result⟩ := solve_source_decides_of_common common
  exact ⟨answer,by simp [solveGraph,read,result]⟩

#print axioms binary_remainder_width
#print axioms binary_remainder_exact
#print axioms solve_graph_exact
#print axioms solve_graph_decides_of_common

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
