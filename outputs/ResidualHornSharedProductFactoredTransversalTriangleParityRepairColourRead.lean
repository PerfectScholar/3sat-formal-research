import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourCounting
import ResidualColourApexFoldRaw

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query Satisfiable)
open ColourApexFold (Colourable group)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key key_eq edgePart exterior forbid in_scope)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

abbrev encodedEnds := ColourApexFold.key

def edgeAtColour (e : Nat × Nat) (c : Color) : Clause Nat := invertRow (forbid e c)

def carriesEdge (vs : List Nat) (r : Clause Nat) : Bool :=
  let e := encodedEnds r
  vs.contains e.1 && vs.contains e.2 && (r == edgeAtColour e 0)

def colourImage (q : Query) : ColourGraph :=
  let vs := (q.1.map group).dedup
  (vs,(q.2.filter (carriesEdge vs)).map encodedEnds)

def checkColourGraph (q : Query) (g : ColourGraph) : Bool :=
  (q == colourQuery g) && g.2.all (fun e => e.1 != e.2)

def readColourGraph (q : Query) : Option ColourGraph :=
  let g := colourImage q
  if checkColourGraph q g then some g else none

private theorem group_colour (v : Nat) : group (colourEquation v) = v := by
  change (3*v+0)/3 = v
  omega

theorem edge_at_colour_ends (e : Nat × Nat) (c : Color) : encodedEnds (edgeAtColour e c) = e := by
  change ((3*e.1+c.val)/3,(3*e.2+c.val)/3) = e
  have bound := c.isLt
  exact Prod.ext (by omega) (by omega)

theorem edge_at_colour_zero {vs : List Nat} {e : Nat × Nat} (first : e.1 ∈ vs) (last : e.2 ∈ vs) (c : Color) :
    carriesEdge vs (edgeAtColour e c) = (c == 0) := by
  unfold carriesEdge
  simp only [edge_at_colour_ends, List.contains_iff_mem.mpr first,List.contains_iff_mem.mpr last,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have heads := congrArg (fun r : Clause Nat => (r.headD (0,false)).1) h
    exact (key_eq.mp heads).2
  · rintro rfl
    rfl

private theorem only_colour_zero {vs : List Nat} {e : Nat × Nat} (first : e.1 ∈ vs) (last : e.2 ∈ vs) :
    (((List.finRange 3).map (edgeAtColour e)).filter (carriesEdge vs)).map encodedEnds = [e] := by
  have h₀ := edge_at_colour_zero first last 0
  have h₁ := edge_at_colour_zero first last 1
  have h₂ := edge_at_colour_zero first last 2
  change (([edgeAtColour e 0,edgeAtColour e 1,edgeAtColour e 2]).filter (carriesEdge vs)).map encodedEnds = [e]
  simp [h₀,h₁,h₂,edge_at_colour_ends]

theorem colour_image_exact {g : ColourGraph} (scope : Scoped g) : colourImage (colourQuery g) = (g.1.dedup,g.2) := by
  have vs : (((colourQuery g).1.map group).dedup) = g.1.dedup := by
    change ((g.1.dedup.map colourEquation).map group).dedup = _
    simp [List.map_map,Function.comp_def,group_colour]
  unfold colourImage
  rw [vs]
  apply congrArg (fun es => (g.1.dedup,es))
  change (((g.2.flatMap edgePart).map invertRow).filter (carriesEdge g.1.dedup)).map encodedEnds = g.2
  simp only [List.map_flatMap,List.filter_flatMap,Function.comp_def,edgePart,List.map_map]
  have go : ∀ es : List (Nat × Nat), es ⊆ g.2 →
      es.flatMap (fun e => List.map encodedEnds (List.filter (carriesEdge g.1.dedup)
        ((List.finRange 3).map (edgeAtColour e)))) = es := by
    intro es sub
    induction es with
    | nil => rfl
    | cons e es ih =>
      have separate := scope e (sub List.mem_cons_self)
      rw [List.flatMap_cons,only_colour_zero (List.mem_dedup.mpr separate.1) (List.mem_dedup.mpr separate.2),
        ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      rfl
  exact go g.2 (fun _ hx => hx)

private theorem candidate_scoped (q : Query) : Scoped (colourImage q) := by
  intro e used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have test := (List.mem_filter.mp hr).2
  simp only [carriesEdge,Bool.and_eq_true,List.contains_iff_mem] at test
  exact test.1

theorem read_colour_checked {q : Query} {g : ColourGraph} (found : readColourGraph q = some g) :
    q = colourQuery g ∧ Scoped g ∧ Loopless g ∧ g.1.Nodup := by
  change (if checkColourGraph q (colourImage q) then some (colourImage q) else none) = some g at found
  split at found
  · rename_i ok
    have equal := Option.some.inj found
    subst g
    have tests := Bool.and_eq_true_iff.mp ok
    exact ⟨beq_iff_eq.mp tests.1,candidate_scoped q,
      fun e used => bne_iff_ne.mp (List.all_eq_true.mp tests.2 e used),List.nodup_dedup _⟩
  · contradiction

theorem read_colour_exact {q : Query} {g : ColourGraph} (found : readColourGraph q = some g) :
    Satisfiable q ↔ Colourable g 3 := by
  obtain ⟨qEq,covered,free,_⟩ := read_colour_checked found
  rw [qEq]
  exact colour_query_exact covered free

theorem read_raw_colour_incident {f : CNF Nat} {g : ColourGraph}
    (found : readColourGraph (paritySource f) = some g) : Incident g := by
  have eq := (read_colour_checked found).1
  intro v hv
  have row : colourEquation v ∈ (paritySource f).1 := by
    rw [eq]
    exact List.mem_map_of_mem (List.mem_dedup.mpr hv)
  have nameLive : key v 0 ∈ (paritySource f).2.vars := by
    exact AffineAbsorption.scope (q := (f,[])) row (in_scope v 0)
  rw [eq] at nameLive
  obtain ⟨r,hr,sign,literal⟩ := CNF.mem_vars.mp nameLive
  obtain ⟨e,he,c,rfl⟩ := edge_cases hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at literal
  refine ⟨e,he,?_⟩
  rcases literal with first | last
  · exact Or.inl (key_eq.mp (congrArg Prod.fst first)).1.symm
  · exact Or.inr (key_eq.mp (congrArg Prod.fst last)).1.symm

theorem read_colour_recovers {g : ColourGraph} (covered : Scoped g) (free : Loopless g) :
    readColourGraph (colourQuery g) = some (g.1.dedup,g.2) := by
  have qEq : colourQuery (g.1.dedup,g.2) = colourQuery g := by
    simp [colourQuery,exterior,List.dedup_idem]
  have safe : g.2.all (fun e => e.1 != e.2) = true :=
    List.all_eq_true.mpr (fun e used => bne_iff_ne.mpr (free e used))
  simp [readColourGraph,colour_image_exact covered,checkColourGraph,qEq,safe]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
