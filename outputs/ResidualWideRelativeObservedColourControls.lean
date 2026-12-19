import ResidualWideRelativeObservedColourHardness
import ResidualWideRelativeObservedColourPadding

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.Controls

open Cslib.Logic.PL
open ColourApexFold (Graph)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

def sample (triangle : Bool) : Graph :=
  (List.range 6,
    links [0,1,2] [3,4,5] ++ [(0,1),(1,2)] ++ if triangle then [(0,2)] else [])

theorem sample_frame (triangle : Bool) : Frame (sample triangle) := by
  have scanned : (sample triangle).2.all (fun e =>
      Decidable.decide (e.1 < 6 ∧ e.2 < 6 ∧ e.1 ≠ e.2)) = true := by cases triangle <;> decide
  have check (e : Edge) (he : e ∈ (sample triangle).2) :
      e.1 < 6 ∧ e.2 < 6 ∧ e.1 ≠ e.2 := of_decide_eq_true (List.all_eq_true.mp scanned e he)
  have named (i : Nat) (hi : i < 6) : i ∈ (sample triangle).1 := List.mem_range.mpr hi
  have nonempty : (sample triangle).1 ≠ [] := fun nil => List.not_mem_nil (nil ▸ named 0 (by decide))
  refine ⟨List.nodup_range,fun e he => ⟨named _ (check e he).1,
    named _ (check e he).2.1⟩,fun e he => (check e he).2.2,nonempty,?_⟩
  have cross (u v : Nat) (hu : u ∈ [0,1,2]) (hv : v ∈ [3,4,5]) :
      (u,v) ∈ (sample triangle).2 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨u,hu,List.mem_map_of_mem hv⟩))
  intro v hv
  have width := List.mem_range.mp hv
  by_cases left : v < 3
  · have vmem : v ∈ [0,1,2] := by interval_cases v <;> decide
    exact ⟨3,named 3 (by decide),4,named 4 (by decide),5,named 5 (by decide),by decide,by decide,by decide,
      (adjacent_iff ..).mpr (Or.inl (cross v 3 vmem (by decide))),
      (adjacent_iff ..).mpr (Or.inl (cross v 4 vmem (by decide))),
      (adjacent_iff ..).mpr (Or.inl (cross v 5 vmem (by decide)))⟩
  · have vmem : v ∈ [3,4,5] := by interval_cases v <;> decide
    exact ⟨0,named 0 (by decide),1,named 1 (by decide),2,named 2 (by decide),by decide,by decide,by decide,
      (adjacent_iff ..).mpr (Or.inr (cross 0 v (by decide) vmem)),
      (adjacent_iff ..).mpr (Or.inr (cross 1 v (by decide) vmem)),
      (adjacent_iff ..).mpr (Or.inr (cross 2 v (by decide) vmem))⟩

theorem sample_sat : ColourApexFold.Colourable (sample false) 3 := by
  let paint (v : Nat) : Color := if v = 0 ∨ v = 2 then 0 else if v = 1 then 1 else 2
  refine ⟨paint,fun u hu v hv linked => ?_⟩
  have a : u < 6 := List.mem_range.mp hu
  have b : v < 6 := List.mem_range.mp hv
  interval_cases u <;> interval_cases v <;> revert linked <;> decide

theorem sample_unsat : ¬ ColourApexFold.Colourable (sample true) 3 := by
  rintro ⟨paint,fit⟩
  have edge (u v : Fin 4) (ne : u ≠ v) : ColourApexFold.adjacent (sample true) u.val v.val = true := by
    fin_cases u <;> fin_cases v <;> first | contradiction | decide
  have injective : Function.Injective (fun u : Fin 4 => paint u.val) := by
    intro u v h
    by_contra diff
    have hu : u.val ∈ (sample true).1 := List.mem_range.mpr (by omega)
    have hv : v.val ∈ (sample true).1 := List.mem_range.mpr (by omega)
    exact fit _ hu _ hv (edge _ _ diff) h
  have count := Fintype.card_le_of_injective _ injective
  simp at count

theorem sample_observed (triangle : Bool) :
    ∃ b,LocalRank.Tables.collect 1 8 (state (sample triangle)) = some b ∧
      CompatibilityClosure.decide b = none ∧ Helly.decide b = none ∧
      ((∃ a,Entry.Exterior.Model b a) ↔ triangle = false) := by
  obtain ⟨b,hit⟩ := observed (sample_frame triangle)
  obtain ⟨one,two⟩ := observed_entry_stalls (sample_frame triangle) hit
  refine ⟨b,hit,one,two,(observed_model_exact (sample_frame triangle) hit).trans ?_⟩
  cases triangle
  · simp [sample_sat]
  · simp [sample_unsat]

theorem literal_palette_not_prepared (s : Board)
    (o : PinSummary.ExteriorScope.GuardImplicationTable.Oracle) (ds : CompatibilityClosure.Domains) :
    Palette.pad s ≠ prepare o ds := by
  let p := Palette.paint 0 []
  let a : Endpoint := (0,p)
  let b : Endpoint := (1,p)
  have r : p ∈ Palette.copies [] := Palette.copies_exact.mpr ⟨0,rfl⟩
  have first : (a,a) ∈ (Palette.pad s).2 :=
    (Palette.edge_iff (Palette.auxiliary_mem s 0) (Palette.auxiliary_mem s 0) r r).mpr (by
      simp [Palette.compatible,Palette.auxiliary])
  have second : (b,b) ∈ (Palette.pad s).2 :=
    (Palette.edge_iff (Palette.auxiliary_mem s 1) (Palette.auxiliary_mem s 1) r r).mpr (by
      simp [Palette.compatible,Palette.auxiliary])
  have missing : (a,b) ∉ (Palette.pad s).2 := by
    intro ok
    have pass := (Palette.edge_iff (Palette.auxiliary_mem s 0) (Palette.auxiliary_mem s 1) r r).mp ok
    simp [Palette.compatible,Palette.auxiliary] at pass
  intro exactImage
  rw [exactImage] at first second missing
  obtain ⟨ha,_,yes⟩ := prepare_pair.mp first
  obtain ⟨hb,_,_⟩ := prepare_pair.mp second
  exact missing (prepare_pair.mpr ⟨ha,hb,yes⟩)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.Controls
