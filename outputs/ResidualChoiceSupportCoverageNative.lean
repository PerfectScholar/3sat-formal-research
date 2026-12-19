import ResidualChoiceSupportCoverage
import ResidualChoiceMaximumRepairNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev V := encVertex
private abbrev R := encList V
private abbrev L := encOptionLabel
private abbrev M := encPair encUnary L
private abbrev T := encTargets L
private abbrev Ids := encList encUnary
private abbrev Indexed := encPair R encUnary
private abbrev Query := encPair Q T

theorem shadows_poly : ComputableInPolyTime (fun p : Input × Mark => shadows p.1 p.2)
    (encPair Q M) Ids := by
  let args := fst (encPair Q M) Indexed
  let row := snd (encPair Q M) Indexed
  have distinct := bool_not.comp (beq row.snd' args.snd'.fst')
  have fits := attaches_poly.comp ((args.fst'.prod row.fst').prod args.snd')
  have filtered := filterWithInput
    (test := fun (p : Input × Mark) (r : List Vertex × Nat) => (r.2 != p.2.1) && attaches p.1 r.1 p.2)
    ((zipIdx R).comp (fst Q M).fst'.fst') (bool_and' distinct fits)
  exact (ComputableInPolyTime.map (snd R encUnary)).comp filtered

theorem support_poly : ComputableInPolyTime (fun p : Input × Mark => support p.1 p.2)
    (encPair Q M) Ids := cons' (snd Q M).fst' shadows_poly

theorem occurrences_poly :
    ComputableInPolyTime (fun p : Input × Targets OptionLabel => occurrences p.1 p.2) Query Ids := by
  let args := fst Query M
  let mark := snd Query M
  have body := support_poly.comp (args.fst'.prod mark)
  exact flatMapWithInput (f := fun (p : Input × Targets OptionLabel) (t : Mark) => support p.1 t)
    (snd Q T) body

theorem additive_poly : ComputableInPolyTime (fun p : Input × Targets OptionLabel => additive p.1 p.2)
    Query encUnary := (length_list encUnary).comp occurrences_poly

theorem coverage_poly : ComputableInPolyTime (fun p : Input × Targets OptionLabel => coverage p.1 p.2)
    Query encUnary :=
  (length_list encUnary).comp ((AutarkyProfile.dedup_poly encUnary).comp occurrences_poly)

theorem certifies_poly :
    ComputableInPolyTime (fun p : Input × Targets OptionLabel => certifies p.1 p.2) Query encBool :=
  bool_and' verifyMaximum_poly (beq coverage_poly ((length_list R).comp (fst Q T).fst'.fst'))

theorem P_eq_NP_of_coverage_value (value : Input → Nat)
    (cost : ComputableInPolyTime value Q encUnary)
    (computes : ∀ q, Shape q ∧ SeparateRows.Separated q ∧ HallProbe.Induced.CoreOnly q →
      ∃ ts, Optimal q ts ∧ value q = coverage q ts)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let decideCore (q : Input) := value q == q.1.1.length
  have n : ComputableInPolyTime (fun q : Input => q.1.1.length) Q encUnary :=
    (length_list R).comp ((id' (encIn := Q)).fst'.fst')
  have native : ComputableInPolyTime decideCore Q encBool := beq cost n
  refine HallProbe.Induced.P_eq_NP_of_core_decider decideCore native ?_ enc
  intro q shape
  obtain ⟨ts,optimal,result⟩ := computes q shape
  change (value q == q.1.1.length) = true ↔ HasTransversal q.1
  rw [beq_iff_eq,result]
  exact optimal_full_iff shape.1 optimal

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage
