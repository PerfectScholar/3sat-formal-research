import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourFallback

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open ColourApexFold (Proper adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def ColourModel (g : ColourGraph) (a : Assignment) : Prop :=
  (colourQuery g).1.Holds a ∧ (colourQuery g).2.eval a = true

private theorem incident_neighbour {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    {v : Nat} (hv : v ∈ g.1) : ∃ u ∈ g.1, adjacent g v u = true := by
  obtain ⟨e,he,locus⟩ := incident v hv
  obtain ⟨u,w⟩ := e
  have ends := covered (u,w) he
  rcases locus with first | second
  · change u = v at first
    subst u
    exact ⟨w,ends.2,adjacent_iff.mpr (Or.inl he)⟩
  · change w = v at second
    subst w
    exact ⟨u,ends.1,adjacent_iff.mpr (Or.inr he)⟩

private theorem edge_not_two_false {g : ColourGraph} {v u : Nat} (link : adjacent g v u = true)
    (c : Color) {a : Assignment} (model : ColourModel g a) (left : a (key v c) = false) :
    a (key u c) = true := by
  obtain ⟨r,hr,shape⟩ := adjacent_colour_clause link c
  have yes := (CNF.eval_eq_true_iff ..).mp model.2 _ hr
  obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  rcases (shape l).mp hl with rfl | rfl
  · exact (Bool.false_ne_true (left.symm.trans bit)).elim
  · exact bit

private theorem model_row_even {g : ColourGraph} {a : Assignment} (on : (colourQuery g).1.Holds a)
    {v : Nat} (hv : v ∈ g.1) : a (key v 0) + (a (key v 1) + (a (key v 2) + 0)) = false :=
  on _ (List.mem_map_of_mem (f := colourEquation) (List.mem_dedup.mpr hv))

private theorem choose_from_even_triple (x y z : Bool) :
    x + (y + (z + 0)) = false → (x || y || z) = true →
      ∃ c : Color, x = decide ((0 : Color) ≠ c) ∧ y = decide ((1 : Color) ≠ c) ∧ z = decide ((2 : Color) ≠ c) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem colour_vertex_has_one_false {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    {a : Assignment} (model : ColourModel g a) {v : Nat} (hv : v ∈ g.1) :
    ∃ c : Color, ∀ d : Color, a (key v d) = decide (d ≠ c) := by
  have atLeast : (a (key v 0) || a (key v 1) || a (key v 2)) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro zero
    have vals : a (key v 0) = false ∧ a (key v 1) = false ∧ a (key v 2) = false := by
      simpa [Bool.or_assoc] using zero
    obtain ⟨u,hu,link⟩ := incident_neighbour covered incident hv
    have a₀ := edge_not_two_false link 0 model vals.1
    have a₁ := edge_not_two_false link 1 model vals.2.1
    have a₂ := edge_not_two_false link 2 model vals.2.2
    have contradiction := model_row_even model.1 hu
    rw [a₀,a₁,a₂] at contradiction
    exact Bool.false_ne_true contradiction.symm
  obtain ⟨c,h₀,h₁,h₂⟩ := choose_from_even_triple _ _ _ (model_row_even model.1 hv) atLeast
  refine ⟨c,fun d => ?_⟩
  fin_cases d
  · exact h₀
  · exact h₁
  · exact h₂

theorem colour_model_decodes {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    {a : Assignment} (model : ColourModel g a) :
    ∃ paint : Nat → Color, Proper g paint ∧ ∀ v ∈ g.1, ∀ d : Color, a (key v d) = decide (d ≠ paint v) := by
  classical
  let paint (v : Nat) : Color := if hv : v ∈ g.1 then (colour_vertex_has_one_false covered incident model hv).choose else 0
  have pattern (v : Nat) (hv : v ∈ g.1) (d : Color) : a (key v d) = decide (d ≠ paint v) := by
    simpa only [paint,dite_eq_left hv] using (colour_vertex_has_one_false covered incident model hv).choose_spec d
  refine ⟨paint,?_,pattern⟩
  intro v hv u hu link same
  have leftFalse : a (key v (paint v)) = false := by simp [pattern v hv]
  have rightTrue := edge_not_two_false link (paint v) model leftFalse
  rw [same,pattern u hu] at rightTrue
  simp at rightTrue

theorem colour_model_encodes {g : ColourGraph} (covered : Scoped g)
    {a : Assignment} {paint : Nat → Color} (proper : Proper g paint)
    (pattern : ∀ v ∈ g.1, ∀ d : Color, a (key v d) = decide (d ≠ paint v)) : ColourModel g a := by
  constructor
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have listed := List.mem_dedup.mp hv
    change a (key v 0) + (a (key v 1) + (a (key v 2) + 0)) = false
    rw [pattern v listed 0,pattern v listed 1,pattern v listed 2]
    generalize paint v = c
    fin_cases c <;> decide
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨e,he,c,rfl⟩ := edge_cases used
    obtain ⟨hv,hu⟩ := covered e he
    have different := proper e.1 hv e.2 hu (adjacent_iff.mpr (Or.inl he))
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases left : c = paint e.1
    · refine ⟨(key e.2 c,true),by simp,?_⟩
      exact (pattern e.2 hu c).trans (decide_eq_true (fun right => different (left.symm.trans right)))
    · exact ⟨(key e.1 c,true),by simp,(pattern e.1 hv c).trans (decide_eq_true left)⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
