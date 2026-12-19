import ResidualLinearPacketSyndromeCutKernel
import ResidualLinearPacketSyndromeCutThreeColumns
import AffineConditionalSyndromeClosedPairBarrier

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open PairInformationBarrier (zero unit direction noTarget yesTarget)

set_option maxHeartbeats 3300000

theorem column_of_nonzero_option {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (h : Tracks t rs cols) {v : Bits} (nonzero : v ≠ zeroWord t)
    (used : v ∈ (PairClosure.asInstance (unmark t rs)).2.flatten) :
    ∃ e ∈ support rs, cols e = v := by
  simp only [PairClosure.asInstance,unmark,List.append_nil,List.mem_flatten] at used
  obtain ⟨block,hb,hv⟩ := used
  obtain ⟨pair,hp,side⟩ := List.mem_flatMap.mp hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at side
  rcases side with rfl | rfl
  · have menu := ((h.rows r hr).1 v).mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at menu
    rcases menu with base | rfl | rfl
    · exact (nonzero base).elim
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩,rfl⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,rfl⟩
  · rw [(h.rows r hr).2,List.mem_singleton] at hv
    exact (nonzero hv).elim

private theorem unitBits_are_units (i : Fin 15) : ofList 15 (unit i.val) = unitColumn i := by
  funext j
  change ((List.range 15).map fun k => k == i.val).getD j.val false = decide (j = i)
  have inside : j.val < ((List.range 15).map fun k => k == i.val).length := by
    simpa only [List.length_map,List.length_range] using j.isLt
  rw [List.getD_eq_getElem _ _ inside,List.getElem_map,List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,Fin.ext_iff]

private theorem observed_units (i : Fin 15) :
    unit i.val ≠ zero ∧ unit i.val ∈ (ClosedPairBarrier.raw noTarget).2.flatten := by
  have verified : ∀ j : Fin 15, unit j.val ≠ zero ∧
      unit j.val ∈ (ClosedPairBarrier.raw noTarget).2.flatten := by decide +kernel
  exact verified i

private theorem observed_directions (k : Fin 3) :
    direction k.val ≠ zero ∧ direction k.val ∈ (ClosedPairBarrier.raw noTarget).2.flatten := by
  have verified : ∀ j : Fin 3, direction j.val ≠ zero ∧
      direction j.val ∈ (ClosedPairBarrier.raw noTarget).2.flatten := by decide +kernel
  exact verified k

private theorem direction_ne_unit (k : Fin 3) (i : Fin 15) : direction k.val ≠ unit i.val := by
  have checked : ∀ a : Fin 3, ∀ j : Fin 15, direction a.val ≠ unit j.val := by decide +kernel
  exact checked k i

private theorem direction_injective : Function.Injective (fun k : Fin 3 => direction k.val) := by
  have checked : ∀ a b : Fin 3, direction a.val = direction b.val → a = b := by decide +kernel
  exact checked

theorem all_nonzero_profiles (d : ThreeColours.Colour) (nonzero : d ≠ ThreeColours.zero) :
    ∃ i : Fin 15, (ofList 15 (direction 0) i,ofList 15 (direction 1) i,ofList 15 (direction 2) i) = d := by
  rcases d with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  all_goals first | exact (nonzero rfl).elim | decide +kernel

theorem closed_pair_witness_has_no_graph {t : Bits} (width : t.length = 15)
    {rs : List MarkedRow} {cols : Edge → Bits} (h : Tracks t rs cols)
    (same : PairClosure.asInstance (unmark t rs) = ClosedPairBarrier.raw t) : False := by
  classical
  have common : (ClosedPairBarrier.raw t).2 = (ClosedPairBarrier.raw noTarget).2 := rfl
  have z : zeroWord t = zero := by simp [zeroWord,zero,width]
  have lift (v : Bits) (nonzero : v ≠ zero) (present : v ∈ (ClosedPairBarrier.raw noTarget).2.flatten) :
      ∃ e ∈ support rs, cols e = v := by
    apply column_of_nonzero_option h (by simpa only [z] using nonzero)
    rwa [same,common]
  have units (i : Fin 15) : ∃ e ∈ support rs, cols e = unit i.val :=
    lift _ (observed_units i).1 (observed_units i).2
  have directions (k : Fin 3) : ∃ e ∈ support rs, cols e = direction k.val :=
    lift _ (observed_directions k).1 (observed_directions k).2
  choose edge among unitRead using units
  choose extra extraAmong extraRead using directions
  let basis : UnitColumns (support rs) (fun e => ofList 15 (cols e)) :=
    ⟨edge,among,fun i => (congrArg (ofList 15) (unitRead i)).trans (unitBits_are_units i)⟩
  have isRest (k : Fin 3) : extra k ∈ basis.rest := by
    have apart : extra k ∉ basis.edges := by
      intro member
      obtain ⟨i,eq⟩ := (basis.mem_edges (extra k)).mp member
      have unitsSame : cols (extra k) = unit i.val := (congrArg cols eq).symm.trans (unitRead i)
      exact direction_ne_unit k i ((extraRead k).symm.trans unitsSame)
    exact List.mem_filter.mpr ⟨extraAmong k,by simp [apart]⟩
  have extrasDistinct : Function.Injective extra := by
    intro a b equal
    exact direction_injective ((extraRead a).symm.trans ((congrArg cols equal).trans (extraRead b)))
  have cut : Presents (support rs) (fun e => ofList 15 (cols e)) :=
    Eq.ndrec (motive := fun m => Presents (support rs) (fun e => ofList m (cols e))) h.cut width
  have ne₀₁ : extra (0 : Fin 3) ≠ extra 1 := fun eq => (by decide : (0 : Fin 3) ≠ 1) (extrasDistinct eq)
  have ne₀₂ : extra (0 : Fin 3) ≠ extra 2 := fun eq => (by decide : (0 : Fin 3) ≠ 2) (extrasDistinct eq)
  have ne₁₂ : extra (1 : Fin 3) ≠ extra 2 := fun eq => (by decide : (1 : Fin 3) ≠ 2) (extrasDistinct eq)
  obtain ⟨missing,nonzero,no⟩ := no_full_three_profile h.distinct cut basis
    (isRest 0) (isRest 1) (isRest 2) ne₀₁ ne₀₂ ne₁₂
  obtain ⟨i,yes⟩ := all_nonzero_profiles missing nonzero
  apply no i
  rw [extraRead 0,extraRead 1,extraRead 2,show (0 : Fin 3).val = 0 from rfl,
    show (1 : Fin 3).val = 1 from rfl,show (2 : Fin 3).val = 2 from rfl]
  exact yes

theorem menu_closed_image_excludes_witness {ms : Menus} (distinct : (allEdges ms).Nodup)
    {t : Bits} (width : t.length = 15) :
    Closure.closed ms ≠ ClosedPairBarrier.raw t := by
  intro same
  obtain ⟨rs,cols,marked,_,tracks⟩ := close_tracks distinct
  have left : (PairClosure.close (Closure.staged ms)).1 = t := congrArg Prod.fst same
  have seen : Tracks t rs cols := left ▸ tracks
  apply closed_pair_witness_has_no_graph width seen
  calc
    PairClosure.asInstance (unmark t rs) =
        PairClosure.asInstance (unmark (PairClosure.close (Closure.staged ms)).1 rs) := by rw [left]
    _ = Closure.closed ms := (congrArg PairClosure.asInstance marked).symm
    _ = ClosedPairBarrier.raw t := same

theorem cnf_closed_image_excludes_pair (f : CNF Nat) :
    Closure.closed (menusFor f) ≠ ClosedPairBarrier.raw noTarget ∧
      Closure.closed (menusFor f) ≠ ClosedPairBarrier.raw yesTarget := by
  have distinct := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ⟨menu_closed_image_excludes_witness distinct rfl,menu_closed_image_excludes_witness distinct rfl⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
