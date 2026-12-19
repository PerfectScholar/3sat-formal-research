import ResidualPhaseChoiceHellyProductGlobalSignedIncidenceTransfer
import ResidualScopeMomentConnected

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open PinSummary.MomentBall
open AutarkyProfile (parityImage parity_sign_lower)

set_option maxHeartbeats 850000
set_option maxRecDepth 10000

attribute [local irreducible] ComputableInPolyTime normalized Connected.image

private theorem connected_exact_three (f : CNF Nat) : (Connected.image 0 f).IsExactThreeDistinct := by
  intro r hr
  have shape := (Connected.image_shape 0 f).1 r hr
  refine ⟨shape.1,List.nodup_iff_length_dedup_eq.mpr ?_⟩
  rw [← List.card_toFinset,List.length_map,shape.1]
  exact shape.2

private theorem connected_no_three (f : CNF Nat) :
    AutarkyWidth.NoSmallAutarky (Connected.image 0 f) 3 := by
  intro s a inside nonempty safe
  let base := BinaryLookahead.reduce f
  let k := Connected.budget 0 f
  have enough : 3 < k := by dsimp [k,Connected.budget]; omega
  have supported : s ⊆ (parityImage k base).vars.toFinset := by simpa only [Connected.image] using inside
  have good : AutarkyWidth.Autarky (parityImage k base) s a := by simpa only [Connected.image] using safe
  have lower := parity_sign_lower k (Nat.zero_lt_of_lt enough) base supported nonempty good false
  exact enough.trans_le (lower.trans (Finset.card_filter_le _ _))

def incidenceHardImage (f : CNF Nat) : CNF Nat := normalized (Connected.image 0 f)

theorem incidence_hard_image_retains (f : CNF Nat) (c : Finset Lit) :
    (∃ q ∈ incidenceHardImage f, (q.map (decode (Connected.image 0 f))).toFinset = c) ↔
      ∃ r ∈ Connected.image 0 f, (r.map shift).toFinset = c :=
  normalized_clause_sets (connected_exact_three f) (connected_no_three f) c

theorem incidence_hard_image_variable_count (f : CNF Nat) :
    (incidenceHardImage f).distinctVars.length = (Connected.image 0 f).distinctVars.length :=
  normalized_variable_count_eq (connected_exact_three f) (connected_no_three f)

theorem incidence_hard_image_correct (f : CNF Nat) :
    (incidenceHardImage f).Satisfiable ↔ f ∈ ThreeSAT :=
  (normalized_exact (Connected.image 0 f)).trans
    ((and_iff_right (fun r hr => ((connected_exact_three f) r hr).1.le)).trans (Connected.image_sat 0 f))

theorem incidence_hard_image_poly : ComputableInPolyTime incidenceHardImage encCNF encCNF := by
  unfold incidenceHardImage
  exact ComputableInPolyTime.comp (f := normalized) (g := Connected.image 0)
    normalized_poly (Connected.image_poly 0)

attribute [local irreducible] incidenceHardImage

def IncidenceHardSAT : Set (CNF Nat) := {q | q ∈ Set.range incidenceHardImage ∧ q.Satisfiable}

theorem incidence_hard_image_npHard : NPHard encCNF IncidenceHardSAT :=
  ThreeSAT_npHard.trans ⟨incidenceHardImage,incidence_hard_image_poly,fun f =>
    ⟨fun yes => ⟨⟨f,rfl⟩,(incidence_hard_image_correct f).mpr yes⟩,
      fun yes => (incidence_hard_image_correct f).mp yes.2⟩⟩

theorem P_eq_NP_of_incidence_hard_image_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve encCNF encBool)
    (correct : ∀ f, solve (incidenceHardImage f) = true ↔ (incidenceHardImage f).Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (incidenceHardImage f))
    (time.comp incidence_hard_image_poly) _ enc
  intro f
  exact (correct f).trans (incidence_hard_image_correct f)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
