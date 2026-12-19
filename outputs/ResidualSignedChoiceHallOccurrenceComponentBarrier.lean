import ResidualSignedChoiceHallOccurrenceComponentCount
import ResidualSignedChoiceHallTightClosureNative
import ResidualPhaseChoiceExistenceBarrier

/-! Width-three padding keeps every residual support component outside the saturation gates. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount

open Cslib.Logic.PL
open OccurrenceBarrier (fromThreeSAT query)
open OccurrenceBarrier.Connected (paddedInput nonemptyInput taut)
open DeficitComponents (cells split subQuery coverGate localSolve)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components (components_perm resources)
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad pad_eval pad_width)
open PairSaturation (options menu)

set_option maxHeartbeats 1600000

def normalize (f : CNF Nat) : CNF Nat := (paddedInput f).map pad

theorem normalize_sat (f : CNF Nat) : (normalize f).Satisfiable ↔ f.Satisfiable := by
  have eval (a : Nat → Bool) : (normalize f).eval a = (paddedInput f).eval a := by
    unfold normalize
    induction (paddedInput f) with
    | nil => rfl
    | cons c rest ih => rw [List.map_cons,CNF.eval_cons,CNF.eval_cons,pad_eval,ih]
  exact (exists_congr (fun a => by rw [eval])).trans (OccurrenceBarrier.Connected.padded_sat f)

theorem normalize_three {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : ∀ c ∈ normalize f,c.length = 3 := by
  intro c found
  obtain ⟨row,there,rfl⟩ := List.mem_map.mp found
  apply pad_width (OccurrenceBarrier.Connected.padded_nonempty f row there)
  rcases List.mem_cons.mp there with rfl | rest
  · decide
  · by_cases empty : f.any List.isEmpty = true
    · simp [nonemptyInput,empty] at rest
      rcases rest with rfl | rfl <;> decide
    · rw [nonemptyInput,ite_eq_right empty] at rest
      exact width row rest

def image (f : CNF Nat) : SignQuery := fromThreeSAT (normalize f)

theorem image_exact (f : CNF Nat) : Feasible (image f).2.1.toFinset (options (image f)) ↔ f.Satisfiable :=
  (OccurrenceBarrier.fromThreeSAT_exact (normalize f)).trans (normalize_sat f)

theorem image_twoSlots (f : CNF Nat) : OccurrenceBarrier.TwoSlots (image f) :=
  OccurrenceBarrier.fromThreeSAT_twoSlots (normalize f)

theorem raw_all_required (f : CNF Nat) (i : Fin (fromThreeSAT f).2.2.length) (b : Bool) :
    options (fromThreeSAT f) i b ⊆ (fromThreeSAT f).2.1.toFinset := by
  intro k hit
  have there := OccurrenceBarrier.query_options f.toThreeOccurrence i b ▸ hit
  obtain ⟨under,_⟩ := OccurrenceBarrier.mem_rowSlots.mp there
  exact List.mem_toFinset.mpr (List.mem_range.mpr under)

theorem raw_no_separator (f : CNF Nat) : OptionalSeparator.separators (fromThreeSAT f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k appeared accepted
  obtain ⟨i,b,hit⟩ := RequiredLock.listed_slots.mp (List.mem_dedup.mp appeared)
  have needed := List.mem_toFinset.mp (raw_all_required f i b hit)
  simp at accepted
  exact accepted.1 needed

theorem raw_no_empty (f : CNF Nat) : OptionalSeparator.rejectEmpty (fromThreeSAT f) = false := by
  apply Bool.eq_false_iff.mpr
  intro empty
  obtain ⟨p,seen,both⟩ := List.any_eq_true.mp empty
  obtain ⟨j,inRange,same⟩ := List.mem_iff_getElem.mp seen
  let i : Fin (fromThreeSAT f).2.2.length := ⟨j,inRange⟩
  have read : (fromThreeSAT f).2.2.getD j ([],[]) = p := by simp [List.getD_eq_getElem?_getD,inRange,same]
  obtain ⟨pick,_,legal⟩ := (TightClosure.ordinary_exact _).mp (TightClosure.raw_occurrence_no_tight f).2.1
  have has := legal i
  change pick i ∈ ((fromThreeSAT f).2.2.getD j ([],[])).1.toFinset ∪
    ((fromThreeSAT f).2.2.getD j ([],[])).2.toFinset at has
  rw [read,List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).1,List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).2] at has
  simp at has

theorem raw_cover {f : CNF Nat} (nonempty : ∀ c ∈ f,c ≠ []) : coverGate (fromThreeSAT f) = true := by
  apply List.all_eq_true.mpr
  intro j needed
  have fits : j < f.toThreeOccurrence.length := List.mem_range.mp needed
  have notEmpty : f.toThreeOccurrence[j] ≠ [] := by
    have used := List.getElem_mem fits
    rcases List.mem_append.mp used with source | links
    · obtain ⟨row,indexed,same⟩ := List.mem_map.mp source
      have listed := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed)
      have size : 0 < row.1.length := List.length_pos_iff.mpr (nonempty row.1 listed)
      apply List.length_pos_iff.mp
      rw [← same,List.length_map,List.length_zipIdx]
      exact size
    · obtain ⟨v,_,there⟩ := List.mem_flatMap.mp links
      have len := CNF.length_of_mem_implicationCycle _ there
      exact List.length_pos_iff.mp (by omega)
  obtain ⟨l,hit⟩ := List.exists_mem_of_ne_nil _ notEmpty
  obtain ⟨i,_,offered⟩ := lit_menu fits hit
  exact List.contains_iff_mem.mpr (RequiredLock.resources_slots.mpr (RequiredLock.listed_slots.mpr ⟨i,l.2,offered⟩))

private theorem settle_none_nonempty {A : Type*} {xs : List A} (notEmpty : xs ≠ []) :
    DeficitComponents.settle (xs.map (fun _ => (none : Option Bool))) = none := by
  have absent : (xs.map (fun _ => (none : Option Bool))).contains (some false) ≠ true := by
    intro hit
    obtain ⟨_,_,impossible⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    contradiction
  rw [DeficitComponents.settle,ite_eq_right absent]
  cases xs with
  | nil => exact (notEmpty rfl).elim
  | cons a rest => rfl

theorem image_components_decline {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    DeficitComponents.run (image f) = none := by
  let g := normalize f
  let q := image f
  have three := normalize_three width
  have all : coverGate q = true := raw_cover (fun c used => by
    have count := three c used
    exact List.length_pos_iff.mp (by omega))
  have hasBlocks : split q ≠ [] := by
    intro empty
    have gpos : 0 < g.length := by simp [g,normalize,paddedInput]
    have needed : 0 ∈ q.2.1 := List.mem_range.mpr (by
      change 0 < g.toThreeOccurrence.length
      rw [CNF.length_toThreeOccurrence]
      omega)
    have cellCount : (cells q).length = 0 := by
      have sizes := (components_perm (cells q)).length_eq
      change (split q).flatten.length = (cells q).length at sizes
      rw [empty] at sizes
      exact sizes.symm
    have used := List.contains_iff_mem.mp (List.all_eq_true.mp all 0 needed)
    rw [List.length_eq_zero_iff.mp cellCount] at used
    simp [resources] at used
  have skip (block : Family) (seen : block ∈ split q) : localSolve (subQuery q block) = none := by
    let sub := subQuery q block
    have gap : sub.2.1.toFinset.card + 2 ≤ 2 * sub.2.2.length := block_deficit (f := g) seen three
    have no0 : PairSaturation.gate sub ≠ true := by
      intro yes
      have eq := ((PairSaturation.gate_exact _).mp yes).1
      rw [Fintype.card_fin] at eq
      omega
    have no1 : PairSaturation.oneGate sub ≠ true := by
      intro yes
      have eq := ((PairSaturation.oneGate_exact _).mp yes).1
      omega
    change localSolve sub = none
    rw [localSolve,ite_eq_right no0,PairSaturation.decideOne,ite_eq_right no1]
  change DeficitComponents.run q = none
  rw [DeficitComponents.run,ite_eq_left all]
  have noTrue : (split q).map (fun block => localSolve (subQuery q block)) =
      (split q).map (fun _ : Family => (none : Option Bool)) := List.map_congr_left skip
  rw [noTrue]
  exact settle_none_nonempty hasBlocks

theorem image_fixed {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : TightClosure.run (image f) = none := by
  have ready : TightClosure.ordinary (image f) = true := (TightClosure.raw_occurrence_no_tight (normalize f)).2.1
  have unchanged : TightClosure.shrink (image f) (TightClosure.reserved (image f)) = image f :=
    TightClosure.raw_occurrence_unchanged (normalize f)
  have empty : OptionalSeparator.rejectEmpty (image f) = false := raw_no_empty (normalize f)
  have sep : OptionalSeparator.separators (image f) = [] := raw_no_separator (normalize f)
  have branch : OptionalSeparator.decideBranch (image f) = none := by
    rw [OptionalSeparator.decideBranch,empty]
    exact image_components_decline width
  rw [TightClosure.run,ite_eq_left ready,unchanged,OptionalSeparator.run,branch,sep]
  rfl

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount
