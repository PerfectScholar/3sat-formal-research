import ResidualChoiceBundleComponentsNative
import ResidualChoiceBundleExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL
open _root_.CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components (components split)

private def c (v : Nat) : Color := Sum.inl v

private def separateExample : Family :=
  [((0,none),[[c 1,c 5],[c 1,c 6],[c 1],[c 2]]),((1,none),[[c 1],[c 2]]),
    ((2,none),[[c 3,c 5],[c 3],[c 4]]),((3,none),[[c 3],[c 4]])]

private theorem separateExample_fixed :
    normalize separateExample = step separateExample := by
  apply normalize_eq_fixed (n := 1)
  · rfl
  · decide +kernel
  · decide +kernel

theorem removing_dominated_choices_splits :
    (components separateExample).length = 1 ∧ ((split separateExample).map List.length) = [2,2] ∧
      (Components.resources (normalize separateExample)).contains (c 5) = false ∧
      (Components.resources (normalize separateExample)).contains (c 6) = false := by
  rw [split,separateExample_fixed]
  decide +kernel

private theorem normalize_four :
    normalize (family failInput) = step^[2] (family failInput) := by
  apply normalize_eq_fixed (n := 2)
  · rfl
  · decide +kernel
  · decide +kernel

theorem earlier_failure_has_empty_menu :
    (normalize (family failInput)).any (fun a => a.2.isEmpty) = true := by
  rw [normalize_four]
  decide +kernel

private def escapeCNF : CNF Nat :=
  [[(2,false),(3,true)],[(2,false),(8,true)],[(4,false),(5,false)],[(3,false),(6,true)],
    [(2,true),(1,false)],[(1,true),(4,true)],[(3,false),(8,false),(6,false)],
    [(4,false),(7,false),(5,true)],[(1,true),(7,true)]]

def escapeInput : Input := labeled escapeCNF

private theorem escape_shape : Shape escapeInput := by
  apply labeled_shape
  · simp [escapeCNF]
  · intro v
    by_cases finite : v < 9
    · interval_cases v <;> decide +kernel
    · have vars : escapeCNF.vars = [2,3,2,8,4,5,3,6,2,1,1,4,3,8,6,4,7,5,1,7] := by decide +kernel
      rw [vars]
      have absent : v ∉ ([2,3,2,8,4,5,3,6,2,1,1,4,3,8,6,4,7,5,1,7] : List Nat) := by
        intro seen
        simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private theorem escape_separated : SeparateRows.Separated escapeInput := by
  have once : ((Coverage.endpoints escapeInput).map Prod.fst).Nodup := by decide +kernel
  intro v w eq first second
  exact List.inj_on_of_nodup_map once ((Coverage.endpoints_exact v).mpr first)
    ((Coverage.endpoints_exact w).mpr second) eq

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12288 in
private theorem escape_core : HallProbe.Induced.CoreOnly escapeInput := by
  have full : HallProbe.fullCore escapeInput = List.range 9 := by decide +kernel
  intro i
  rw [full]
  exact List.mem_range.mpr i.isLt

private theorem escape_grouped : wellGrouped escapeInput = true :=
  wellGrouped_aligned escape_shape (labeled_aligned _) escape_separated

private def raw : Family :=
  [((0,some 1),[[c 2],[c 2,c 8],[c 2,c 3],[c 3,c 8]]),
   ((2,some 7),[[c 4],[c 4,c 7],[c 4,c 5],[c 5,c 7]]),
   ((3,some 6),[[c 3],[c 3,c 8],[c 3,c 6],[c 8,c 6]]),
   ((5,some 8),[[c 1],[c 1,c 7],[c 4,c 1],[c 4,c 7]]),
   ((4,none),[[c 2],[c 1]])]

private def normalized : Family :=
  [((0,some 1),[[c 2],[c 3,c 8]]),
   ((2,some 7),[[c 4],[c 7]]),
   ((3,some 6),[[c 3],[c 8]]),
   ((5,some 8),[[c 1],[c 4,c 7]]),
   ((4,none),[[c 2],[c 1]])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem table_escape : family escapeInput = raw := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem normal_escape : normalize (family escapeInput) = normalized := by
  rw [table_escape]
  apply normalize_eq_fixed (n := 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def first : Group := (0,some 1)
private def second : Group := (2,some 7)
private def third : Group := (3,some 6)
private def fourth : Group := (5,some 8)
private def fifth : Group := (4,none)

private def menuFor (g : Group) : List Bundle := (normalized.filter (fun a => a.1 == g)).flatMap Prod.snd

private theorem actual (g : Group) (picked : Group → Bundle)
    (inG : g ∈ normalized.map Prod.fst) (chosen : ∀ a ∈ normalized, picked a.1 ∈ a.2) :
    picked g ∈ menuFor g := by
  obtain ⟨a,found,same⟩ := List.mem_map.mp inG
  exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨found,beq_iff_eq.mpr same⟩,same ▸ chosen a found⟩

private theorem conflict (chosen : Group → Bundle) {a b : Group} (ag : a ∈ normalized.map Prod.fst)
    (bg : b ∈ normalized.map Prod.fst) (ne : a ≠ b)
    (apart : ∀ x ∈ normalized, ∀ y ∈ normalized, x.1 ≠ y.1 → List.Disjoint (chosen x.1) (chosen y.1)) :
    List.Disjoint (chosen a) (chosen b) := by
  obtain ⟨x,hx,sx⟩ := List.mem_map.mp ag
  obtain ⟨y,hy,sy⟩ := List.mem_map.mp bg
  have different : x.1 ≠ y.1 := fun eq => ne (sx.symm.trans (eq.trans sy))
  simpa only [sx,sy] using apart x hx y hy different

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
private theorem escape_rejects : ¬ Packable normalized := by
  rintro ⟨pick,chosen,apart⟩
  have allKeys : ([first,second,third,fourth,fifth] : List Group).all (normalized.map Prod.fst).contains = true := by
    decide +kernel
  have key (g : Group) (seen : g ∈ [first,second,third,fourth,fifth]) : g ∈ normalized.map Prod.fst :=
    List.contains_iff_mem.mp (List.all_eq_true.mp allKeys g seen)
  have hA := key first (by decide)
  have hB := key second (by decide)
  have hC := key third (by decide)
  have hD := key fourth (by decide)
  have hE := key fifth (by decide)
  have choicesA : (menuFor first).all (fun b => b.contains (c 2) || (b.contains (c 3) && b.contains (c 8))) = true := by
    decide +kernel
  have choicesB : (menuFor second).all (fun b => b.contains (c 4) || b.contains (c 7)) = true := by decide +kernel
  have choicesC : (menuFor third).all (fun b => b.contains (c 3) || b.contains (c 8)) = true := by decide +kernel
  have choicesD : (menuFor fourth).all (fun b => b.contains (c 1) || (b.contains (c 4) && b.contains (c 7))) = true := by
    decide +kernel
  have choicesE : (menuFor fifth).all (fun b => b.contains (c 2) || b.contains (c 1)) = true := by decide +kernel
  have gotA : c 2 ∈ pick first ∨ (c 3 ∈ pick first ∧ c 8 ∈ pick first) := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] using
      List.all_eq_true.mp choicesA _ (actual first pick hA chosen)
  have gotB : c 4 ∈ pick second ∨ c 7 ∈ pick second := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp choicesB _ (actual second pick hB chosen)
  have gotC : c 3 ∈ pick third ∨ c 8 ∈ pick third := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp choicesC _ (actual third pick hC chosen)
  have gotD : c 1 ∈ pick fourth ∨ (c 4 ∈ pick fourth ∧ c 7 ∈ pick fourth) := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] using
      List.all_eq_true.mp choicesD _ (actual fourth pick hD chosen)
  have gotE : c 2 ∈ pick fifth ∨ c 1 ∈ pick fifth := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp choicesE _ (actual fifth pick hE chosen)
  have sepAC := List.disjoint_left.mp (conflict pick hA hC (by decide) apart)
  have sepDB := List.disjoint_left.mp (conflict pick hD hB (by decide) apart)
  have haveTwo := gotA.resolve_right (fun ⟨three,eight⟩ => gotC.elim (sepAC three) (sepAC eight))
  have haveOne := gotD.resolve_right (fun ⟨four,seven⟩ => gotB.elim (sepDB four) (sepDB seven))
  exact gotE.elim ((List.disjoint_left.mp (conflict pick hA hE (by decide) apart)) haveTwo)
    ((List.disjoint_left.mp (conflict pick hD hE (by decide) apart)) haveOne)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
private theorem escape_unlabeled : Unlabeled normalized := by
  let chosen := [[c 1],[c 4,c 7],[c 2],[c 3],[c 8]]
  have listed : chosen.all (normalized.flatMap Prod.snd).contains = true := by decide +kernel
  exact ⟨chosen,by decide +kernel,fun b h => List.contains_iff_mem.mp (List.all_eq_true.mp listed b h),by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
theorem one_connected_block_still_keeps_the_global_obstruction :
    Shape escapeInput ∧ SeparateRows.Separated escapeInput ∧ HallProbe.Induced.CoreOnly escapeInput ∧
      (split (family escapeInput)).length = 1 ∧
      (normalize (family escapeInput)).all (fun a => !a.2.isEmpty) = true ∧
      Unlabeled (normalize (family escapeInput)) ∧ ¬ HasTransversal escapeInput.1 := by
  have unique : ((family escapeInput).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup escapeInput
  have obstruction : ¬ HasTransversal escapeInput.1 := by
    intro yes
    have packed := (family_exact escape_shape escape_grouped).mpr yes
    have reduced := (normalize_exact unique).mpr packed
    rw [normal_escape] at reduced
    exact escape_rejects reduced
  refine ⟨escape_shape,escape_separated,escape_core,?_,?_,normal_escape.symm ▸ escape_unlabeled,obstruction⟩
  · rw [split,normal_escape]
    decide +kernel
  · rw [normal_escape]
    decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface
