import ResidualLinearSingleBinaryScan
import ResidualEmptyAffineBinaryFeedbackNative

/-! A spare padding block leaves a private clause invisible to every two-pin single scan. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.TwoTerminal.ThreeBoundaryPadding
open PinSummary.ExteriorScope.SharedBinaryProbeClosure
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open DistinctSupports (support support_mem)

set_option maxHeartbeats 950000
set_option maxRecDepth 4500

private theorem three_choices (c : Clause Nat) (few : c.length ≤ 2)
    (read : Literal Nat → Nat) (mark : Fin 3 → Nat) (distinct : Function.Injective mark) :
    ∃ i, ∀ l ∈ c, read l ≠ mark i := by
  by_contra! all
  have covered : Finset.univ.image mark ⊆ (c.map read).toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,hl,eq⟩ := all i
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
  have lower := Finset.card_le_card covered
  rw [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin] at lower
  have upper := List.toFinset_card_le (c.map read)
  rw [List.length_map] at upper
  omega

private theorem hub_or_connector {t : Tag} (legal : Legal t) {x : Nat} (on : x ∈ scope t) :
    x = t.2 ∨ x / 64 = t.1 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp on
  have edge : t.2 < 3 := legal
  have nextEdge := next_small edge
  by_cases hp : exposed k
  · rcases port_cases (exposed_port (t := t) hp) with hub | left | right
    · rw [hub,label_hub edge]
      exact Or.inl rfl
    · rw [left,label_local (by omega)]
      exact Or.inr (by omega)
    · rw [right,label_local (by omega)]
      exact Or.inr (by omega)
  · rw [private_place (Finset.mem_range.mp hk) hp]
    exact Or.inr (by have width := Finset.mem_range.mp hk; omega)

private theorem private_incidence {f : CNF Nat} {t : Tag} (legal : Legal t)
    {k : Nat} (small : k < 9) (privateName : ¬ exposed k)
    {r : Clause Nat} (used : r ∈ pad 0 f) {l : Literal Nat} (hit : l ∈ r)
    (atName : l.1 = place t k) : r ∈ gadget t := by
  rcases List.mem_append.mp used with input | padding
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp input
    obtain ⟨old,_,same⟩ := List.mem_map.mp hit
    have eq : source old.1 = place t k := (congrArg Prod.fst same).trans atName
    have residue := private_residue legal privateName
    rw [← eq,source_residue] at residue
    omega
  · obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp padding
    have found : place t k ∈ scope s := row_scope inside (support_mem.mpr ⟨l,hit,atName⟩)
    have eq := private_owner (tag_legal hs) legal small privateName found
    exact eq ▸ inside

private abbrev privateClause : Clause Nat := [(3,true),(4,false),(5,true)]

theorem padded_has_offScan {f : CNF Nat} {c : Clause Nat} (few : c.length ≤ 2) :
    ∃ r ∈ (pad 0 f).dedup, SingleScan.OffScan (pad 0 f).dedup c r := by
  obtain ⟨s,missConnector⟩ := three_choices c few (fun l => l.1 / 64)
    (fun v => spare v.val) (by
      intro x y eq
      apply Fin.ext
      change 2*x.val+1 = 2*y.val+1 at eq
      omega)
  obtain ⟨j,missHub⟩ := three_choices c few Prod.fst Fin.val Fin.val_injective
  let t : Tag := (spare s.val,j.val)
  have legal : Legal t := j.isLt
  have tagged : t ∈ tags 0 f := tags_mem.mpr ⟨List.mem_append_right _
    (List.mem_map_of_mem (List.mem_range.mpr s.isLt)),legal⟩
  have rowIn : privateClause ∈ TwoTerminal.ThreeBoundaryNeutral.table := by decide +kernel
  let r := privateClause.relabel (place t)
  have inGadget : r ∈ gadget t := List.mem_map_of_mem rowIn
  refine ⟨r,List.mem_dedup.mpr (own tagged inGadget),?_⟩
  intro q hq l hl meets
  obtain ⟨w,hrw,sameName⟩ := support_mem.mp meets
  obtain ⟨old,hold,placed⟩ := List.mem_map.mp hrw
  have smallPrivate : old.1 < 9 ∧ ¬ exposed old.1 := by
    simp [privateClause] at hold
    rcases hold with rfl | rfl | rfl <;> decide
  have eq : l.1 = place t old.1 := sameName.symm.trans (congrArg Prod.fst placed).symm
  have inside := private_incidence legal smallPrivate.1 smallPrivate.2 (List.mem_dedup.mp hq) hl eq
  apply Finset.disjoint_left.mpr
  intro v inQ inC
  obtain ⟨p,hp,rfl⟩ := support_mem.mp inC
  rcases hub_or_connector legal (row_scope inside inQ) with hub | connector
  · exact missHub p hp hub
  · exact missConnector p hp connector

theorem source_single_scan_none (f : CNF Nat) :
    PinSummary.ExteriorScope.SharedBinaryProbeClosure.run (sourceImage f) = none := by
  refine SingleScan.run_eq_none (f := sourceImage f) (source_ready f).linear ?_
  intro c used
  have width := ((BinaryCoreSummary.catalog_spec _ _).mp used).1
  exact padded_has_offScan (f := LinearEncoding.reduce f) width

attribute [local irreducible] TwoSAT.solve EmptyAffine.close PinSummary.ExteriorScope.SharedBinaryProbeClosure.run

theorem source_binary_feedback_refutations_only (f : CNF Nat) :
    EmptyAffine.emptySourceRun (sourceImage f) =
      if !TwoSAT.solve (EmptyAffine.close (sourceImage f)) then some false else none := by
  unfold EmptyAffine.emptySourceRun
  rw [source_single_scan_none]

attribute [local irreducible] ComputableInPolyTime in
theorem source_refutation_only_poly :
    ComputableInPolyTime (fun f => if !TwoSAT.solve (EmptyAffine.close (sourceImage f))
      then some false else none) encCNF (encOption encBool) :=
  (ite' (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp EmptyAffine.close_poly))
    (const (some false)) (const none)).comp source_poly

theorem source_sat_unresolved {f : CNF Nat} (sat : f ∈ EUThreeSAT) :
    Saturation.run (sourceImage f) = none := by
  rw [hard_image_eq_binary_feedback,source_binary_feedback_refutations_only]
  cases hit : TwoSAT.solve (EmptyAffine.close (sourceImage f))
  · exfalso
    have verdict : Saturation.run (sourceImage f) = some false :=
      (hard_image_eq_binary_feedback f).trans ((source_binary_feedback_refutations_only f).trans (by simp [hit]))
    exact Bool.false_ne_true ((Saturation.run_exact verdict).mpr ((source_correct f).mpr sat))
  · rfl

theorem binary_feedback_image_coverage_false :
    ¬ (∀ f : CNF Nat, ∃ b, EmptyAffine.emptySourceRun (sourceImage f) = some b) := by
  intro covered
  let f : CNF Nat := [[(1,true),(2,true),(3,true)]]
  have sat : f ∈ EUThreeSAT := ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),
    ⟨fun _ => true,by decide +kernel⟩⟩
  obtain ⟨b,hit⟩ := covered f
  have unresolved := source_sat_unresolved sat
  rw [hard_image_eq_binary_feedback,hit] at unresolved
  contradiction

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core
