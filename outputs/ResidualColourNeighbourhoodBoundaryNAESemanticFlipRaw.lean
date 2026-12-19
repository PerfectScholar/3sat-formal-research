import ResidualColourNeighbourhoodBoundaryNAESemanticFlipNative
import ResidualColourNeighbourhoodBoundaryNAEGraphRecoveryRaw

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev H := encPair (encList encNat) (encList (encPair encNat encNat))

def readSource (q : CNF Nat) : Option (CNF Nat) :=
  (readColourGraph (paritySource q)).bind recover

theorem read_source_poly : ComputableInPolyTime readSource C (encOption C) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => recover g) (read_colour_graph_poly.comp parity_source_poly)
    (const (encOut := encOption C) none) (recover_poly.comp (snd C H))).of_enc_eq (fun q => by
      cases h : readColourGraph (paritySource q) <;> simp [readSource,h])

def raw (f : CNF Nat) : CNF Nat := rawColourQuery (graph (bank (guarded f)))

theorem raw_poly : ComputableInPolyTime raw C C :=
  raw_colour_query_poly.comp (graph_poly.comp (bank_poly.comp guarded_poly))

private theorem scoped_graph (f : CNF Nat) : Scoped (graph (bank f)) := by
  have cover := actual_site_cover f
  intro e used
  obtain ⟨p,part,localEdge⟩ := cover.covers e used
  obtain ⟨x,y⟩ := (cover.legal p part).1 e localEdge
  exact ⟨cover.names p part x,cover.names p part y⟩

theorem raw_decodes (f : CNF Nat) : readSource (raw f) = some (guarded f) := by
  let g := graph (bank (guarded f))
  have read : readColourGraph (paritySource (rawColourQuery g)) = some (g.1.dedup,g.2) := by
    rw [raw_colour_source_exact (canonical_incident (guarded f))]
    exact read_colour_recovers (scoped_graph (guarded f)) (canonical_loopless (guarded f))
  have same : SameGraph (g.1.dedup,g.2) g := ⟨fun _ => List.mem_dedup,fun _ _ => rfl⟩
  have source := recover_exact.mpr ⟨(guarded_in_promise f).1,same⟩
  change (readColourGraph (paritySource (rawColourQuery g))).bind recover = _
  rw [read,Option.bind_some]
  exact source

theorem raw_is_sat (f : CNF Nat) : (raw f).Satisfiable := by
  have target := guarded_in_promise f
  let g := graph (bank (guarded f))
  change (rawColourQuery g).Satisfiable
  exact (raw_colour_query_exact g).mpr
    ((colour_query_exact (scoped_graph (guarded f)) (canonical_loopless (guarded f))).mpr
      ((graph_exact target.1).mpr target.2.1))

theorem raw_enters_promise (f : CNF Nat) :
    (∀ r ∈ raw f, r.length ≤ 3) ∧ (raw f).Satisfiable ∧
      readSource (raw f) = some (guarded f) ∧
      (guarded f).IsExactThreeDistinct ∧ (guarded f).vars.count 2 = 1 :=
  ⟨raw_colour_width _,raw_is_sat f,raw_decodes f,(guarded_in_promise f).1,(guarded_in_promise f).2.2⟩

def RawCounterexample : Set (CNF Nat) :=
  {q | ∃ s, readSource q = some s ∧ ¬ Stable s}

theorem raw_membership_iff (f : CNF Nat) : raw f ∈ RawCounterexample ↔ f ∈ EUThreeSAT := by
  constructor
  · rintro ⟨s,read,fail⟩
    have same : s = guarded f := Option.some.inj (read.symm.trans (raw_decodes f))
    exact (guarded_unstable_iff f).mp (same ▸ fail)
  · exact fun yes => ⟨guarded f,raw_decodes f,(guarded_unstable_iff f).mpr yes⟩

theorem raw_reduce : PolyTimeReducible C C EUThreeSAT RawCounterexample :=
  ⟨raw,raw_poly,fun f => (raw_membership_iff f).symm⟩

theorem raw_counterexample_npHard : NPHard C RawCounterexample := EUThreeSAT_npHard.trans raw_reduce

theorem P_eq_NP_if_decides_raw_promised_symmetry (test : CNF Nat → Bool)
    (time : ComputableInPolyTime test C encBool)
    (exact : ∀ q f, (∀ r ∈ q, r.length ≤ 3) → q.Satisfiable → readSource q = some f →
      f.IsExactThreeDistinct → f.vars.count 2 = 1 → (test q = true ↔ Stable f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have source : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !test (raw f),bool_not.comp (time.comp raw_poly),fun f => ?_⟩
    obtain ⟨width,sat,read,sourceWidth,count⟩ := raw_enters_promise f
    have yes := exact (raw f) (guarded f) width sat read sourceWidth count
    have invert (b : Bool) : b ≠ true ↔ (!b) = true := by cases b <;> decide
    exact (guarded_unstable_iff f).symm.trans ((not_congr yes).symm.trans (invert _))
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P source enc

#print axioms raw_poly
#print axioms raw_enters_promise
#print axioms raw_membership_iff
#print axioms raw_reduce
#print axioms raw_counterexample_npHard
#print axioms P_eq_NP_if_decides_raw_promised_symmetry

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
