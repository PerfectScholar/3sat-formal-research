import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesTerminal
import ResidualColourDegreeAttachmentHardness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ColourApexFold (ShortCycleFree adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open ColourApexFold.DegreeAttachment
  (InputGraph attach attach_min_degree attach_scope attach_exact attach_short_cycle_free base base_scoped
    base_short_cycle_free base_exact attach_poly)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def hardGraph (cap : Nat) (g : InputGraph) : ColourGraph :=
  attach (cap+3) (base g)

def hardRaw (cap : Nat) (g : InputGraph) : CNF Nat :=
  rawColourQuery (hardGraph cap g)

private theorem hard_scope (cap : Nat) (g : InputGraph) : Scoped (hardGraph cap g) :=
  attach_scope (base_scoped g)

private theorem hard_short_cycles (cap : Nat) (g : InputGraph) : ShortCycleFree (hardGraph cap g) :=
  attach_short_cycle_free (base_scoped g) (base_short_cycle_free g)

private theorem hard_degree (cap : Nat) (g : InputGraph) : LargeDegree (hardGraph cap g) cap :=
  attach_min_degree (cap+3) (base g)

private theorem hard_incident (cap : Nat) (g : InputGraph) : Incident (hardGraph cap g) := by
  intro v used
  have bound := hard_degree cap g v used
  have someNeighbour : neighbours (hardGraph cap g) v ≠ [] := by
    intro none
    rw [none,List.length_nil] at bound
    omega
  obtain ⟨w,see⟩ := List.exists_mem_of_ne_nil _ someNeighbour
  rcases adjacent_iff.mp (mem_neighbours.mp see).2.2 with forward | backward
  · exact ⟨(v,w),forward,Or.inl rfl⟩
  · exact ⟨(w,v),backward,Or.inr rfl⟩

theorem hard_raw_exact (cap : Nat) (g : InputGraph) : (hardRaw cap g).Satisfiable ↔ g ∈ ThreeColoring :=
  (raw_colour_query_exact _).trans
    ((colour_query_exact (hard_scope cap g) (hard_short_cycles cap g).noLoop).trans
      ((attach_exact (base_scoped g)).trans (base_exact g)))

private theorem attach_graph_poly (cap : Nat) :
    ComputableInPolyTime (hardGraph cap) encGraph
      (encPair (encList encNat) (encList (encPair encNat encNat))) :=
  (attach_poly (cap+3)).comp (ColourApexFold.LargeGirthPadding.pad_poly.comp
    ColourApexFold.SquareParityPadding.fromStandard_poly)

theorem hard_raw_poly (cap : Nat) : ComputableInPolyTime (hardRaw cap) encGraph encCNF :=
  raw_colour_query_poly.comp (attach_graph_poly cap)

private theorem refine_decoded {g : ColourGraph} {cap : Nat} (free : ShortCycleFree g)
    (degree : LargeDegree g cap) : Probe.solveGraph cap (g.1.dedup,g.2) = none := by
  have safe : ShortCycleFree (g.1.dedup,g.2) :=
    ⟨free.noLoop,free.noTriangle,free.noSquare⟩
  apply two_stage_stalls safe
  intro v used
  have exactly : neighbours (g.1.dedup,g.2) v = neighbours g v := by
    simp [neighbours,adjacent,List.dedup_idem]
  rw [exactly]
  exact degree v (List.mem_dedup.mp used)

theorem hard_raw_stalls (cap : Nat) (g : InputGraph) : Probe.solveCNF cap (hardRaw cap g) = none := by
  have read : readColourGraph (paritySource (hardRaw cap g)) = some ((hardGraph cap g).1.dedup,(hardGraph cap g).2) := by
    unfold hardRaw
    rw [raw_colour_source_exact (hard_incident cap g),
      read_colour_recovers (hard_scope cap g) (hard_short_cycles cap g).noLoop]
  simp only [Probe.solveCNF,read,Option.bind_some]
  exact refine_decoded (hard_short_cycles cap g) (hard_degree cap g)

def StalledRawSAT (cap : Nat) : Set (CNF Nat) :=
  {f | (∀ row ∈ f,row.length ≤ 3) ∧ Probe.solveCNF cap f = none ∧ f.Satisfiable}

theorem stalled_raw_reduction (cap : Nat) :
    PolyTimeReducible encGraph encCNF ThreeColoring (StalledRawSAT cap) :=
  ⟨hardRaw cap,hard_raw_poly cap,fun g =>
    ⟨fun yes => ⟨raw_colour_width _,hard_raw_stalls cap g,(hard_raw_exact cap g).mpr yes⟩,
      fun has => (hard_raw_exact cap g).mp has.2.2⟩⟩

theorem stalled_raw_npHard (cap : Nat) : NPHard encCNF (StalledRawSAT cap) :=
  ThreeColoring_npHard.trans (stalled_raw_reduction cap)

theorem three_sat_to_stalled (cap : Nat) :
    PolyTimeReducible encCNF encCNF ThreeSAT (StalledRawSAT cap) :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans (stalled_raw_reduction cap)

theorem P_eq_NP_if_decides_stalled (cap : Nat) (decideSAT : CNF Nat → Bool)
    (time : ComputableInPolyTime decideSAT encCNF encBool)
    (correct : ∀ f, (∀ row ∈ f,row.length ≤ 3) → Probe.solveCNF cap f = none →
      (decideSAT f = true ↔ f.Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨decideSAT ∘ hardRaw cap,time.comp (hard_raw_poly cap),fun g =>
    ((correct _ (raw_colour_width _) (hard_raw_stalls cap g)).trans (hard_raw_exact cap g)).symm⟩

#print axioms reads_board
#print axioms newDifference
#print axioms newEquality
#print axioms opposite_trial_survives
#print axioms rounds_only_original
#print axioms finish_accepts
#print axioms representatives_identical
#print axioms reduces_to_original_relations
#print axioms reduction_keeps_short_cycles
#print axioms degree_forces_large_regions
#print axioms triple_attempt_stalls
#print axioms three_port_terminal_stalls
#print axioms two_stage_stalls
#print axioms hard_raw_exact
#print axioms hard_raw_poly
#print axioms hard_raw_stalls
#print axioms stalled_raw_npHard
#print axioms three_sat_to_stalled
#print axioms P_eq_NP_if_decides_stalled

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles
