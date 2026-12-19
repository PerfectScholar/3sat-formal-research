import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn)
open AffineClauseVolume (Query Satisfiable encQuery)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key scope_poly exterior_poly)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (stable_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery

theorem invert_row_poly : ComputableInPolyTime invertRow R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

private theorem colour_equation_poly : ComputableInPolyTime colourEquation N encEqn :=
  encAffineEquation_mk_polyTime N scope_poly (const (encOut := B) false)

theorem colour_query_poly : ComputableInPolyTime colourQuery H Q := by
  let vertices := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V (encList E))
  let affine := (map colour_equation_poly).comp vertices
  exact affine.prod ((map invert_row_poly).comp exterior_poly)

theorem hard_image_poly : ComputableInPolyTime hardImage encGraph Q :=
  colour_query_poly.comp ((ColourApexFold.DegreeAttachment.attach_poly 4).comp stable_poly)

def ClosedDefectSAT : Set Query := {q | ClosedDefectInput q ∧ Satisfiable q}

theorem colour_to_closed_defects : PolyTimeReducible encGraph Q ThreeColoring ClosedDefectSAT :=
  ⟨hardImage,hard_image_poly,fun g =>
    ⟨fun yes => ⟨hard_image_closed g,(hard_image_exact g).mpr yes⟩,fun yes => (hard_image_exact g).mp yes.2⟩⟩

theorem three_sat_to_closed_defects : PolyTimeReducible encCNF Q ThreeSAT ClosedDefectSAT :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans colour_to_closed_defects

theorem closed_defects_npHard : NPHard Q ClosedDefectSAT :=
  ThreeColoring_npHard.trans colour_to_closed_defects

theorem P_eq_NP_of_closed_defect_solver (solve : Query → Bool)
    (time : ComputableInPolyTime solve Q B)
    (exact : ∀ q, ClosedDefectInput q → (solve q = true ↔ Satisfiable q))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ hardImage,time.comp hard_image_poly,fun g =>
    ((exact _ (hard_image_closed g)).trans (hard_image_exact g)).symm⟩

def colourGate (v : Nat) : AffineCertificate.Gate := (key v 0,key v 1,key v 2,false)

def rawColourQuery (g : ColourGraph) : CNF Nat :=
  (g.1.dedup.flatMap fun v => AffineCertificate.rows (colourGate v)) ++ (colourQuery g).2

theorem raw_colour_query_exact (g : ColourGraph) : (rawColourQuery g).Satisfiable ↔ Satisfiable (colourQuery g) := by
  let gates : CNF Nat := g.1.dedup.flatMap fun v => AffineCertificate.rows (colourGate v)
  have truth (a : Nat → Bool) : gates.eval a = true ↔ (colourQuery g).1.Holds a := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro all e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      apply (AffineCertificate.rows_equation a (colourGate v)).mp
      exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => all r (List.mem_flatMap.mpr ⟨v,hv,hr⟩))
    · intro all r hr
      obtain ⟨v,hv,used⟩ := List.mem_flatMap.mp hr
      have localFit : (colourEquation v).Holds a := all _ (List.mem_map_of_mem hv)
      exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation a (colourGate v)).mpr localFit) r used
  change (∃ a, (gates ++ (colourQuery g).2 : CNF Nat).eval a = true) ↔ Satisfiable (colourQuery g)
  simp only [CNF.eval_append,Bool.and_eq_true,truth,Satisfiable]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
