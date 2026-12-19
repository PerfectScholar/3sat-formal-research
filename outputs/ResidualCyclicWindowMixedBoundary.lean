import ResidualCyclicWindowLogBoundary
import ResidualFourCubeComponentNative
import ResidualProbeNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.FourCube.ComponentFrames (consistent consistent_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (assignment_fixes)
open CanonicalResidual.SameScopeTrim (value)
open BoundaryStates (Fits)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CommonNeighbors (proposed cycleProbe)

set_option maxRecDepth 22500
set_option maxHeartbeats 18000000

abbrev UnitWork := Formula × Formula

def sharedNames (xs : List Nat) (row : Clause Nat) : List Nat :=
  (row.map Prod.fst).dedup.filter xs.contains

def mixedRow (xs : List Nat) (row : Clause Nat) : Bool :=
  supportedBy xs row || decide (2 ≤ (sharedNames xs row).length)

def mixedSplit (f : Formula) (xs : List Nat) : BoundaryJob :=
  (xs,f.filter (mixedRow xs),f.filter (fun r => !(mixedRow xs r)))

def mixedJob (f : Formula) : BoundaryJob := mixedSplit f (mandatoryScope f)

def wordPlan (job : BoundaryJob) (bits : List Bool) : Formula :=
  let boundary := boundaryPins job.1 bits
  let remainder := job.2.1.restrictList boundary
  let pins := boundary ++ remainder.flatten
  if !Probe.emptyRow remainder && consistent pins then [pins] else []

def mixedPlans (f : Formula) (job : BoundaryJob) : Formula :=
  (boundedWords f job.1).flatMap (wordPlan job)

def inspectUnitWork (job : UnitWork) (order : List Nat) : Option Bool :=
  if valid job.1 order then
    let bank := prepare job.1 order
    some (job.2.any (acceptsPins bank))
  else none

def runUnitWork (job : UnitWork) : Option Bool :=
  if job.2.isEmpty then some false
  else (proposed job.1).findSome? (inspectUnitWork job)

def runMixed (f : Formula) (job : BoundaryJob) : Option Bool :=
  if job.1.length ≤ logLimit f then runUnitWork (job.2.2,mixedPlans f job) else none

def mixedProbe (f : Formula) : Option Bool :=
  if FiveBoundary.widthCheck f then runMixed f (mixedJob f) else none

private def UnitCut (job : BoundaryJob) : Prop :=
  ∀ r ∈ job.2.1, r.length ≤ 3 ∧ mixedRow job.1 r = true

private theorem rows_restrict_sublist (f : Formula) (pins : Clause Nat) {r : Clause Nat}
    (used : r ∈ f.restrictList pins) : ∃ orig ∈ f, r.Sublist orig := by
  induction pins generalizing f with
  | nil => exact ⟨r,used,List.Sublist.refl _⟩
  | cons l tail ih =>
    rw [CNF.restrictList_cons] at used
    obtain ⟨mid,hm,smaller⟩ := ih (f.restrict l.1 l.2) used
    obtain ⟨orig,ho,_,rfl⟩ := CNF.mem_restrict.mp hm
    exact ⟨orig,ho,smaller.trans List.filter_sublist⟩

private theorem boundaryPins_names (xs : List Nat) (bits : List Bool) :
    (boundaryPins xs bits).map Prod.fst = xs := by
  simp [boundaryPins,List.map_map,Function.comp_def]

private theorem sharedNames_count_le (xs : List Nat) (r : Clause Nat) :
    (sharedNames xs r).length ≤ (r.filter (fun l => xs.contains l.1)).length := by
  have nd : (sharedNames xs r).Nodup := (List.nodup_dedup _).filter _
  have sub : sharedNames xs r ⊆ (r.filter (fun l => xs.contains l.1)).map Prod.fst := by
    intro v used
    obtain ⟨onRow,onScope⟩ := List.mem_filter.mp used
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.mem_dedup.mp onRow)
    exact List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simpa only [eq] using onScope⟩,eq⟩
  simpa only [List.length_map] using nd.length_le_of_subset sub

theorem mixed_residual_is_unit {job : BoundaryJob} (cut : UnitCut job) (bits : List Bool)
    {r : Clause Nat} (used : r ∈ job.2.1.restrictList (boundaryPins job.1 bits)) : r.length ≤ 1 := by
  let pins := boundaryPins job.1 bits
  obtain ⟨orig,hr,sub⟩ := rows_restrict_sublist job.2.1 pins used
  obtain ⟨width,selected⟩ := cut orig hr
  have unassigned (l : Literal Nat) (there : l ∈ r) : (!job.1.contains l.1) = true := by
    have occurs : l.1 ∈ (job.2.1.restrictList pins).vars :=
      CNF.mem_vars.mpr ⟨r,used,l.2,l.eta ▸ there⟩
    have avoids := (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset job.2.1 pins
      (List.mem_toFinset.mpr occurs))).2
    rw [show pins.map Prod.fst = job.1 from boundaryPins_names _ _] at avoids
    have absent := Bool.eq_false_of_not_eq_true (fun present => avoids (List.mem_toFinset.mpr (List.contains_iff_mem.mp present)))
    simp only [absent,Bool.not_false]
  have shrink := sub.filter (fun l => !job.1.contains l.1)
  rw [List.filter_eq_self.mpr unassigned] at shrink
  have bound := shrink.length_le
  rcases Bool.or_eq_true_iff.mp selected with all | two
  · have empty : (orig.filter (fun l => !job.1.contains l.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl
      have selected := List.all_eq_true.mp all l hl
      intro impossible
      rw [selected] at impossible
      cases impossible
    rw [empty] at bound
    simp only [List.length_nil] at bound
    omega
  · have many := (of_decide_eq_true two).trans (sharedNames_count_le job.1 orig)
    have counts := List.length_eq_length_filter_add (l := orig) (fun l => job.1.contains l.1)
    omega

private theorem singleton_of_unit_width {r : Clause Nat} (width : r.length ≤ 1) (ne : r ≠ []) :
    ∃ l : Literal Nat, r = [l] := by
  cases r with
  | nil => contradiction
  | cons l rest =>
    have only : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
    exact ⟨l,by rw [only]⟩

private theorem unit_formula_fits {g : Formula} {a : Nat → Bool}
    (narrow : ∀ r ∈ g, r.length ≤ 1) (model : g.eval a = true) : Fits a g.flatten := by
  intro l used
  obtain ⟨r,hr,inside⟩ := List.mem_flatten.mp used
  have ne : r ≠ [] := fun eq => by simp [eq] at inside
  obtain ⟨k,rfl⟩ := singleton_of_unit_width (narrow r hr) ne
  obtain rfl := List.mem_singleton.mp inside
  exact CNF.eval_eq_of_mem_singleton hr model

private theorem unit_formula_eval {g : Formula} {a : Nat → Bool}
    (narrow : ∀ r ∈ g, r.length ≤ 1) (nonempty : Probe.emptyRow g = false) (model : Fits a g.flatten) :
    g.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have ne : r ≠ [] := fun eq => by
    have appears := (Probe.emptyRow_iff g).mpr (eq ▸ hr)
    simp [nonempty] at appears
  obtain ⟨l,rfl⟩ := singleton_of_unit_width (narrow r hr) ne
  exact (Clause.eval_eq_true_iff ..).mpr
    ⟨l,List.mem_cons_self,model l (List.mem_flatten.mpr ⟨[l],hr,List.mem_cons_self⟩)⟩

private theorem pins_from_model (xs : List Nat) (a : Nat → Bool) :
    Fits a (boundaryPins xs (xs.map a)) := by
  intro l used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  simp [value,List.idxOf_lt_length_iff.mpr hv]

private theorem plan_from_model {f : Formula} {job : BoundaryJob}
    (short : job.1.length ≤ logLimit f) (cut : UnitCut job) {a : Nat → Bool}
    (extraModel : job.2.1.eval a = true) :
    ∃ pins ∈ mixedPlans f job, Fits a pins := by
  let bits := job.1.map a
  let boundary := boundaryPins job.1 bits
  let remainder := job.2.1.restrictList boundary
  let pins := boundary ++ remainder.flatten
  have listed : bits ∈ boundedWords f job.1 := by
    simp [boundedWords,min_eq_left short,bits,Cslib.BitString.mem_enumList]
  have fits := pins_from_model job.1 a
  have remains : remainder.eval a = true := by
    rw [CNF.eval_restrictList,assignment_fixes _ a fits]
    exact extraModel
  have noEmpty : Probe.emptyRow remainder = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    have bad := (CNF.eval_eq_true_iff ..).mp remains [] ((Probe.emptyRow_iff _).mp h)
    cases bad
  have unitFits := unit_formula_fits (fun _ h => mixed_residual_is_unit cut bits h) remains
  have allFits : Fits a pins := by
    intro l used
    exact (List.mem_append.mp used).elim (fits l) (unitFits l)
  have yes := (consistent_exact pins).mpr ⟨a,allFits⟩
  refine ⟨pins,List.mem_flatMap.mpr ⟨bits,listed,?_⟩,allFits⟩
  change pins ∈ (if !Probe.emptyRow remainder && consistent pins then [pins] else [])
  simp [noEmpty,yes]

theorem mixedPlans_exact {f : Formula} {job : BoundaryJob} {order : List Nat}
    (short : job.1.length ≤ logLimit f) (cut : UnitCut job) (ready : valid job.2.2 order = true) :
    (mixedPlans f job).any (acceptsPins (prepare job.2.2 order)) = true ↔
      CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨pins,listed,answer⟩
    obtain ⟨bits,_,produced⟩ := List.mem_flatMap.mp listed
    let boundary := boundaryPins job.1 bits
    let remainder := job.2.1.restrictList boundary
    let bundle := boundary ++ remainder.flatten
    change pins ∈ (if !Probe.emptyRow remainder && consistent bundle then [bundle] else []) at produced
    split at produced
    · rename_i allowed
      obtain rfl := List.mem_singleton.mp produced
      obtain ⟨emptyCheck,consistentCheck⟩ := Bool.and_eq_true_iff.mp allowed
      have good : Probe.emptyRow remainder = false := by simpa only [Bool.not_eq_true'] using emptyCheck
      obtain ⟨core,coreModel,pinsOnOrder⟩ := (acceptsPins_exact ready bundle).mp answer
      obtain ⟨base,dictionary⟩ := (consistent_exact bundle).mp consistentCheck
      let a (v : Nat) := if v ∈ order then core v else base v
      have fits : Fits a bundle := by
        intro l used
        by_cases h : l.1 ∈ order
        · simpa [a,h] using pinsOnOrder l used h
        · simpa [a,h] using dictionary l used
      have coreYes : job.2.2.eval a = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        have agree := Clause.eval_congr (σ := a) (τ := core) (c := r)
          (fun l hl => by simp [a,covered_name (l := l) ready hr hl])
        exact agree.trans ((CNF.eval_eq_true_iff ..).mp coreModel r hr)
      have leftover : remainder.eval a = true :=
        unit_formula_eval (fun _ h => mixed_residual_is_unit cut bits h) good
          (fun l hl => fits l (List.mem_append_right _ hl))
      have extraYes : job.2.1.eval a = true := by
        have keeps : CNF.applyAssignList boundary a = a :=
          assignment_fixes boundary a (fun l hl => fits l (List.mem_append_left _ hl))
        rwa [CNF.eval_restrictList,keeps] at leftover
      exact ⟨a,by rw [CNF.eval_append]; exact Bool.and_eq_true_iff.mpr ⟨extraYes,coreYes⟩⟩
    · exact (List.not_mem_nil produced).elim
  · rintro ⟨a,model⟩
    rw [CNF.eval_append] at model
    obtain ⟨extraYes,coreYes⟩ := Bool.and_eq_true_iff.mp model
    obtain ⟨pins,listed,agrees⟩ := plan_from_model short cut extraYes
    exact ⟨pins,listed,(acceptsPins_exact ready pins).mpr ⟨a,coreYes,fun l hl _ => agrees l hl⟩⟩

private theorem inspect_unit_work_exact {f : Formula} {job : BoundaryJob} {order : List Nat} {b : Bool}
    (short : job.1.length ≤ logLimit f) (cut : UnitCut job)
    (found : inspectUnitWork (job.2.2,mixedPlans f job) order = some b) :
    b = true ↔ CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  unfold inspectUnitWork at found
  split at found
  · rename_i ready
    exact (Option.some.inj found) ▸ mixedPlans_exact short cut ready
  · cases found

theorem runMixed_exact {f : Formula} {job : BoundaryJob} {b : Bool} (cut : UnitCut job)
    (found : runMixed f job = some b) : b = true ↔ CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  unfold runMixed at found
  split at found
  · rename_i short
    unfold runUnitWork at found
    split at found
    · rename_i empty
      rw [← Option.some.inj found]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨a,model⟩
        rw [CNF.eval_append] at model
        obtain ⟨pins,listed,_⟩ := plan_from_model short cut (Bool.and_eq_true_iff.mp model).1
        have absent : mixedPlans f job = [] := List.isEmpty_iff.mp empty
        rw [absent] at listed
        exact (List.not_mem_nil listed).elim
    · obtain ⟨order,_,picked⟩ := first_some found
      exact inspect_unit_work_exact short cut picked
  · cases found

theorem mixedProbe_exact {f : Formula} {b : Bool} (found : mixedProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold mixedProbe at found
  split at found
  · rename_i ternary
    have cut : UnitCut (mixedJob f) := by
      intro r used
      obtain ⟨belongs,chose⟩ := List.mem_filter.mp used
      exact ⟨(FiveBoundary.widthCheck_exact f).mp ternary r belongs,chose⟩
    refine (runMixed_exact cut found).trans (exists_congr (fun a => ?_))
    change CNF.eval a (f.filter (mixedRow (mandatoryScope f)) ++
      f.filter (fun r => !(mixedRow (mandatoryScope f) r))) = true ↔ _
    rw [partition_eval]
  · cases found

private theorem matching_unit_orders (job : UnitWork) :
    (∃ b, (proposed job.1).findSome? (inspectUnitWork job) = some b) ↔
      ∃ b, cycleProbe job.1 = some b := by
  unfold cycleProbe
  rw [first_exists,first_exists]
  apply exists_congr
  intro order
  apply and_congr_right
  intro _
  cases ready : valid job.1 order <;> simp [inspectUnitWork,inspect,ready]

theorem mixedProbe_scope (f : Formula) :
    (∃ b, mixedProbe f = some b) ↔
      FiveBoundary.widthCheck f = true ∧ (mandatoryScope f).length ≤ logLimit f ∧
        ((mixedPlans f (mixedJob f)).isEmpty = true ∨ ∃ b, cycleProbe (mixedJob f).2.2 = some b) := by
  by_cases width : FiveBoundary.widthCheck f = true
  · simp only [mixedProbe,width,ite_true,true_and]
    unfold runMixed
    change (∃ b, (if (mandatoryScope f).length ≤ logLimit f then
      runUnitWork ((mixedJob f).2.2,mixedPlans f (mixedJob f)) else none) = some b) ↔ _
    by_cases short : (mandatoryScope f).length ≤ logLimit f
    · simp only [short,ite_true,true_and]
      unfold runUnitWork
      cases empty : (mixedPlans f (mixedJob f)).isEmpty
      · simpa only [empty,Bool.false_eq_true,ite_false,false_or] using
          matching_unit_orders ((mixedJob f).2.2,mixedPlans f (mixedJob f))
      · simp
    · simp [short]
  · simp [mixedProbe,width]

theorem mixedProbe_layout_total {f : Formula} {n : Nat} {ren : Nat ↪ Nat}
    (width : FiveBoundary.widthCheck f = true) (short : (mandatoryScope f).length ≤ logLimit f)
    (layout : CommonNeighbors.Layout n ren (mixedJob f).2.2) : ∃ b, mixedProbe f = some b :=
  (mixedProbe_scope f).mpr ⟨width,short,Or.inr (CommonNeighbors.cycleProbe_layout_total layout)⟩

#print axioms mixed_residual_is_unit
#print axioms mixedPlans_exact
#print axioms runMixed_exact
#print axioms mixedProbe_exact
#print axioms mixedProbe_scope
#print axioms mixedProbe_layout_total

end CanonicalResidual.SettledCutBarriers.CyclicWindow
