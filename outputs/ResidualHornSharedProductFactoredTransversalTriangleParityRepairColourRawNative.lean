import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawProjection
import ResidualAffineCertificateNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Satisfiable encQuery)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key_poly exterior_poly)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard stable_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev T := encPair N (encPair N (encPair N B))
private abbrev C := encCNF

private theorem colour_gate_poly : ComputableInPolyTime colourGate N T :=
  (key_poly 0).prod ((key_poly 1).prod ((key_poly 2).prod (const (encOut := B) false)))

theorem raw_colour_query_poly : ComputableInPolyTime rawColourQuery H C := by
  let vs := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V (encList E))
  let gates := (CanonicalResidual.NAE.listFlatMap_poly (AffineCertificate.rows_poly.comp colour_gate_poly)).comp vs
  exact listAppend' gates ((snd (AffineRows.encSystem) C).comp colour_query_poly)

theorem raw_colour_width (g : ColourGraph) : ∀ r ∈ rawColourQuery g,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with gates | edges
  · obtain ⟨v,_,here⟩ := List.mem_flatMap.mp gates
    simp only [AffineCertificate.rows,colourGate,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 3
  · rw [(colour_edges_positive edges).1]
    decide

def rawHardImage (g : Standard) : CNF Nat := rawColourQuery (sourceGraph g)

theorem raw_hard_image_poly : ComputableInPolyTime rawHardImage encGraph C :=
  raw_colour_query_poly.comp ((ColourApexFold.DegreeAttachment.attach_poly 4).comp stable_poly)

theorem raw_hard_source (g : Standard) : paritySource (rawHardImage g) = hardImage g :=
  raw_colour_source_exact (source_incident g)

theorem raw_hard_image_exact (g : Standard) : (rawHardImage g).Satisfiable ↔ g ∈ ThreeColoring :=
  (raw_colour_query_exact (sourceGraph g)).trans (hard_image_exact g)

def RawClosedDefectInput (f : CNF Nat) : Prop :=
  (∀ r ∈ f,r.length ≤ 3) ∧ ClosedDefectInput (paritySource f)

theorem raw_hard_image_closed (g : Standard) : RawClosedDefectInput (rawHardImage g) := by
  refine ⟨raw_colour_width _,?_⟩
  rw [raw_hard_source]
  exact hard_image_closed g

def RawClosedDefectSAT : Set (CNF Nat) := {f | RawClosedDefectInput f ∧ f.Satisfiable}

theorem colour_to_raw_closed_defects : PolyTimeReducible encGraph C ThreeColoring RawClosedDefectSAT :=
  ⟨rawHardImage,raw_hard_image_poly,fun g =>
    ⟨fun yes => ⟨raw_hard_image_closed g,(raw_hard_image_exact g).mpr yes⟩,
      fun yes => (raw_hard_image_exact g).mp yes.2⟩⟩

theorem three_sat_to_raw_closed_defects : PolyTimeReducible C C ThreeSAT RawClosedDefectSAT :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans colour_to_raw_closed_defects

theorem raw_closed_defects_npHard : NPHard C RawClosedDefectSAT :=
  ThreeColoring_npHard.trans colour_to_raw_closed_defects

theorem P_eq_NP_of_raw_closed_defect_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve C B)
    (exact : ∀ f, RawClosedDefectInput f → (solve f = true ↔ f.Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ rawHardImage,time.comp raw_hard_image_poly,fun g =>
    ((exact _ (raw_hard_image_closed g)).trans (raw_hard_image_exact g)).symm⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
