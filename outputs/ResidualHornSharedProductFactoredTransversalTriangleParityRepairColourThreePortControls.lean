import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourThreePortNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort

open Cslib.Logic.PL
open ColourApexFold (adjacent_iff Colourable)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection.Discovery (component)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxRecDepth 16000
set_option maxHeartbeats 3300000

private def star : ColourGraph := ([0,1,2,3],[(0,3),(1,3),(2,3)])

def StarRelation (a b c : Color) : Prop := ∃ d : Color,d ≠ a ∧ d ≠ b ∧ d ≠ c

theorem star_boundary_exact (boundary : Nat → Color) :
    Extends star [0,1,2] boundary ↔ StarRelation (boundary 0) (boundary 1) (boundary 2) := by
  constructor
  · rintro ⟨p,proper,equal⟩
    refine ⟨p 3,?_,?_,?_⟩
    · rw [← equal 0 (by decide)]
      exact (proper 0 (by decide) 3 (by decide) (by decide)).symm
    · rw [← equal 1 (by decide)]
      exact (proper 1 (by decide) 3 (by decide) (by decide)).symm
    · rw [← equal 2 (by decide)]
      exact (proper 2 (by decide) 3 (by decide) (by decide)).symm
  · rintro ⟨d,first,second,last⟩
    let paint (v : Nat) := if v = 3 then d else boundary v
    have onEdge {u v : Nat} (edge : (u,v) ∈ star.2) : paint u ≠ paint v := by
      simp only [star,List.mem_cons,List.not_mem_nil,or_false] at edge
      rcases edge with h | h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simpa [paint] using first.symm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simpa [paint] using second.symm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simpa [paint] using last.symm
    refine ⟨paint,?_,?_⟩
    · intro u _ v _ edge
      rcases adjacent_iff.mp edge with uv | vu
      · exact onEdge uv
      · exact (onEdge vu).symm
    · intro v used
      have notCentre : v ≠ 3 := by
        intro eq
        subst v
        exact (by decide : 3 ∉ ([0,1,2] : List Nat)) used
      simp [paint,notCentre]

theorem star_not_pairwise :
    ¬ ∃ R12 R13 R23 : Color → Color → Prop,
      ∀ a b c, StarRelation a b c ↔ R12 a b ∧ R13 a c ∧ R23 b c := by
  rintro ⟨R12,R13,R23,exact⟩
  have first := (exact 0 1 1).mp ⟨2,by decide,by decide,by decide⟩
  have second := (exact 0 0 2).mp ⟨1,by decide,by decide,by decide⟩
  have third := (exact 1 1 2).mp ⟨0,by decide,by decide,by decide⟩
  obtain ⟨d,h0,h1,h2⟩ := (exact 0 1 2).mpr ⟨first.1,second.2.1,third.2.2⟩
  have impossible (x : Fin 3) : x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by
    intro x0 x1 x2
    fin_cases x <;> simp_all
  exact impossible d h0 h1 h2

theorem star_code_replay :
    (codes.map fun k => capped 1 (star,(0,1,2),k)) =
      [some true,some true,some true,some true,some false] := by decide +kernel

private def leftSide : List Nat := [0,1,2]
private def rightSide : List Nat := [3,4,5]
private def k33 : ColourGraph :=
  (leftSide ++ rightSide,leftSide.flatMap fun u => rightSide.map (u,·))

private theorem complete_edges {u v : Nat} :
    (u,v) ∈ k33.2 ↔ u ∈ leftSide ∧ v ∈ rightSide := by
  constructor
  · intro used
    obtain ⟨a,ha,inner⟩ := List.mem_flatMap.mp used
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp inner
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨ha,hb⟩
  · rintro ⟨hu,hv⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩

private theorem left_range {n : Nat} (used : n ∈ leftSide) : n < 3 := by
  simp only [leftSide,List.mem_cons,List.not_mem_nil,or_false] at used
  omega

private theorem right_range {n : Nat} (used : n ∈ rightSide) : 3 ≤ n := by
  simp only [rightSide,List.mem_cons,List.not_mem_nil,or_false] at used
  omega

private theorem k33_scope : Scoped k33 := by
  intro ⟨u,v⟩ used
  have h := complete_edges.mp used
  exact ⟨List.mem_append_left _ h.1,List.mem_append_right _ h.2⟩

private theorem k33_loopless : Loopless k33 := by
  intro ⟨u,v⟩ edge
  have h := complete_edges.mp edge
  exact Nat.ne_of_lt (lt_of_lt_of_le (left_range h.1) (right_range h.2))

private theorem k33_incident : Incident k33 := by
  intro v used
  rcases List.mem_append.mp used with left | right
  · exact ⟨(v,3),complete_edges.mpr ⟨left,by decide⟩,Or.inl rfl⟩
  · exact ⟨(0,v),complete_edges.mpr ⟨by decide,right⟩,Or.inr rfl⟩

private theorem k33_colourable : Colourable k33 3 := by
  let paint (v : Nat) : Color := if v < 3 then 0 else 1
  have proper {u v : Nat} (edge : (u,v) ∈ k33.2) : paint u ≠ paint v := by
    have both := complete_edges.mp edge
    have left := left_range both.1
    have right := Nat.not_lt_of_ge (right_range both.2)
    simp [paint,left,right]
  refine ⟨paint,?_⟩
  intro u _ v _ adjacent
  rcases adjacent_iff.mp adjacent with uv | vu
  · exact proper uv
  · exact (proper vu).symm

private theorem k33_component (seed : Nat) (listed : seed ∈ rightSide) :
    component (innerFrame k33 [0,1,2],seed) = [seed] := by
  have noArcs : (innerFrame k33 [0,1,2]).2 = [] := rfl
  have names : (innerFrame k33 [0,1,2]).1 = rightSide := rfl
  unfold component TerminalCut.Ports.flood
  rw [noArcs,names]
  have connected (v : Nat) : Merge.connected [] seed v = (v == seed) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      have walk := (Merge.connected_exact _ _ _).mp yes
      cases walk with
      | refl => simp
      | tail _ arc => rcases arc with edge | edge <;> cases edge
    · intro eq
      have same : v = seed := beq_iff_eq.mp eq
      subst v
      exact (Merge.connected_exact _ _ _).mpr .refl
  rw [funext connected]
  simp only [rightSide,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide +kernel

theorem k33_regions : regions k33 (pins (0,1,2)) = [[],[3],[4],[5]] := by
  unfold regions ColourApexFold.TilePartialScan.parts
  change [] :: (rightSide.map fun seed => component (innerFrame k33 [0,1,2],seed)).dedup = _
  simp only [rightSide,List.map_cons,List.map_nil,k33_component 3 (by decide),k33_component 4 (by decide),
    k33_component 5 (by decide)]
  rfl

theorem k33_raw_solved : solveCNF 1 (rawColourQuery k33) = some true := by
  have read : readColourGraph (paritySource (rawColourQuery k33)) = some k33 := by
    rw [raw_colour_source_exact k33_incident,read_colour_recovers k33_scope k33_loopless]
    rfl
  have valid : Ordered k33 (0,1,2) := by
    refine ⟨fun v pin => List.mem_append_left _ ?_,by decide,by decide⟩
    exact pin
  have small : ∀ r ∈ regions k33 (pins (0,1,2)),r.length ≤ 1 := by
    rw [k33_regions]
    decide +kernel
  obtain ⟨b,out⟩ := solve_cnf_of_small_parts 1 read valid small
  have sat : (rawColourQuery k33).Satisfiable := (raw_colour_query_exact _).mpr
    ((colour_query_exact k33_scope k33_loopless).mpr k33_colourable)
  rw [(solve_cnf_exact 1 out).mpr sat] at out
  exact out

private theorem remaining_of_three {a b c p q : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ u ∈ [a,b,c], u ≠ p ∧ u ≠ q := by
  by_contra impossible
  have blocked (x : Nat) (used : x ∈ [a,b,c]) : x = p ∨ x = q := by
    by_cases hp : x = p
    · exact Or.inl hp
    by_cases hq : x = q
    · exact Or.inr hq
    exact (impossible ⟨x,used,hp,hq⟩).elim
  have ha := blocked a (by simp)
  have hb := blocked b (by simp)
  have hc := blocked c (by simp)
  omega

theorem k33_no_two_port_width_one (e : ColourApexFold.Edge) :
    ∃ r ∈ TwoPortCount.CommonPair.pieces (k33,e),1 < r.length := by
  obtain ⟨u,left,ua,ub⟩ : ∃ u ∈ leftSide, u ≠ e.1 ∧ u ≠ e.2 :=
    remaining_of_three (by decide) (by decide) (by decide)
  obtain ⟨v,right,va,vb⟩ : ∃ v ∈ rightSide, v ≠ e.1 ∧ v ≠ e.2 :=
    remaining_of_three (by decide) (by decide) (by decide)
  let g := ColourApexFold.TwoPortProjection.Discovery.frame (k33,e)
  have liveU : u ∈ g.1 := ColourApexFold.TwoPortProjection.Discovery.mem_available.mpr
    ⟨List.mem_append_left _ left,ua,ub⟩
  have liveV : v ∈ g.1 := ColourApexFold.TwoPortProjection.Discovery.mem_available.mpr
    ⟨List.mem_append_right _ right,va,vb⟩
  have link : ColourApexFold.adjacent g u v = true :=
    (ColourApexFold.induced_adjacent (g := k33) liveU liveV).trans
      (adjacent_iff.mpr (Or.inl (complete_edges.mpr ⟨left,right⟩)))
  let r := component (g,u)
  have first : u ∈ r := ColourApexFold.TwoPortProjection.Discovery.mem_component.mpr ⟨liveU,.refl⟩
  have next : v ∈ r := ColourApexFold.TwoPortProjection.Discovery.mem_component.mpr
    ⟨liveV,.tail .refl (adjacent_iff.mp link)⟩
  refine ⟨r,ColourApexFold.TilePartialScan.component_listed liveU,?_⟩
  have pair : ([u,v] : List Nat).Nodup := by
    have apart := Nat.ne_of_lt (lt_of_lt_of_le (left_range left) (right_range right))
    simp [apart]
  have lower : ([u,v] : List Nat).length ≤ r.length := List.Nodup.length_le_of_subset pair (by
    intro x used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> assumption)
  exact lower

#print axioms boundary_factors
#print axioms canonical_three_colours
#print axioms colourable_in_codes
#print axioms capped_exact
#print axioms collect_exact
#print axioms code_result_exact
#print axioms solve_cnf_exact
#print axioms solve_at_of_small_parts
#print axioms solve_cnf_of_small_parts
#print axioms capped_poly
#print axioms candidates_poly
#print axioms solve_cnf_poly
#print axioms star_boundary_exact
#print axioms star_not_pairwise
#print axioms star_code_replay
#print axioms k33_raw_solved
#print axioms k33_no_two_port_width_one

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort
