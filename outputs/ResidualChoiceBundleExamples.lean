import ResidualChoiceBundleSelection
import ResidualChoiceSupportCoverageExamples
import ResidualChoiceHallInducedExact

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL

private def symmetryCNF : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,true),(2,false),(3,false)],[(1,false)]]

theorem orientations_merge :
    let q := labeled symmetryCNF
    let pair : Group := (0,some 1)
    pair ∈ groups q ∧ wellGrouped q = true ∧
      (doubles (pool q) pair ++
        crossed (palette (marked q)) (colorsAt (marked q) 0) (colorsAt (marked q) 1)).length = 7 ∧
      (bundles q pair).length = 4 := by
  decide +kernel

private def failCNF : CNF Nat :=
  [[(1,true)],[(3,false),(2,true)],[(1,false),(2,false)],[(1,false),(3,true)]]

def failInput : Input := labeled failCNF

private def color (v : Nat) : Color := Sum.inl v

private theorem failure_shape : Shape failInput := by
  apply labeled_shape
  · simp [failCNF]
  · intro v
    by_cases finite : v < 4
    · interval_cases v <;> decide +kernel
    · have vars : failCNF.vars = [1,3,2,1,2,1,3] := by decide +kernel
      rw [vars]
      have absent : v ∉ ([1,3,2,1,2,1,3] : List Nat) := by
        intro seen
        simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private theorem failure_separated : SeparateRows.Separated failInput := by
  have one : ((Coverage.endpoints failInput).map Prod.fst).Nodup := by decide +kernel
  intro v w same first second
  exact List.inj_on_of_nodup_map one ((Coverage.endpoints_exact v).mpr first) ((Coverage.endpoints_exact w).mpr second) same

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem failure_core : HallProbe.Induced.CoreOnly failInput := by
  have full : HallProbe.fullCore failInput = List.range 4 := by decide +kernel
  intro i
  rw [full]
  exact List.mem_range.mpr i.isLt

private def pair : Group := (2,some 3)
private def left : Group := (0,none)
private def right : Group := (1,none)

private theorem checks :
    pair ∈ groups failInput ∧ left ∈ groups failInput ∧ right ∈ groups failInput ∧
      wellGrouped failInput = true ∧ (family failInput).length = 3 := by decide +kernel

private theorem ignore_group_accepts : Unlabeled (family failInput) := by
  let chosen : List Bundle := [[color 1],[color 2],[color 3]]
  have offered : chosen.all ((family failInput).flatMap Prod.snd).contains = true := by decide +kernel
  exact ⟨chosen,by rw [checks.2.2.2.2]; rfl,
    fun b h => List.contains_iff_mem.mp (List.all_eq_true.mp offered b h),by decide +kernel⟩

private theorem original_groups_reject : ¬ Packable (family failInput) := by
  rintro ⟨choose,offered,apart⟩
  let place (g : Group) := (g,bundles failInput g)
  have cell (g : Group) (hg : g ∈ groups failInput) : place g ∈ family failInput :=
    List.mem_map_of_mem hg
  have p := cell pair checks.1
  have l := cell left checks.2.1
  have r := cell right checks.2.2.1
  have availableL := offered (place left) l
  have availableR := offered (place right) r
  have availableP := offered (place pair) p
  have onlyLeft : (bundles failInput left).all (fun cs => cs.contains (color 1)) = true := by decide +kernel
  have leftColor : color 1 ∈ choose left := List.contains_iff_mem.mp (List.all_eq_true.mp onlyLeft _ availableL)
  have pairRules : (bundles failInput pair).all (fun cs =>
      cs.contains (color 1) || (cs.contains (color 2) && cs.contains (color 3))) = true := by decide +kernel
  have possibilities : color 1 ∈ choose pair ∨ color 2 ∈ choose pair ∧ color 3 ∈ choose pair := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp pairRules _ availableP
  have notOne : color 1 ∉ choose pair :=
    fun also => (List.disjoint_left.mp (apart _ l _ p (by decide))) leftColor also
  obtain ⟨two,three⟩ := possibilities.resolve_left notOne
  have rightRules : (bundles failInput right).all (fun cs => cs.contains (color 2) || cs.contains (color 3)) = true := by
    decide +kernel
  have rightColors : color 2 ∈ choose right ∨ color 3 ∈ choose right := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp rightRules _ availableR
  have independent := List.disjoint_left.mp (apart _ p _ r (by decide))
  exact rightColors.elim (independent two) (independent three)

theorem forgetting_groups_is_inexact :
    Shape failInput ∧ SeparateRows.Separated failInput ∧ HallProbe.Induced.CoreOnly failInput ∧
      wellGrouped failInput = true ∧ ¬ HasTransversal failInput.1 ∧ Unlabeled (family failInput) := by
  have checked := checks.2.2.2.1
  exact ⟨failure_shape,failure_separated,failure_core,checked,
    fun yes => original_groups_reject ((family_exact failure_shape checked).mpr yes),ignore_group_accepts⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection
