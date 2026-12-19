import CoverageBoxV2Witness

/-! A short, partial contrast with the seven-row outside witness. This file
does not assert that the new input is outside the box. -/
namespace CanonicalResidual.Coverage.CoverageBoxV2

open ThreeGroupsOneException (Formula)

/-- Because the box already tests fanout, missing the bounded fanout is
necessary for every outside witness, not a feature that can distinguish two. -/
theorem outside_fanout_none {maxCap cap : Nat} {f : Formula}
    (h : Outside maxCap f) (small : cap ≤ maxCap) : ConflictFanout.query cap f = none := by
  cases hf : ConflictFanout.query cap f with
  | none => rfl
  | some b =>
    exfalso
    apply h.2
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨cap,small,?_⟩
    unfold CoveragePortfolio.run
    cases h₁ : BicliqueAuto.combined cap f with
    | some a => exact ⟨a,by simp [h₁]⟩
    | none =>
      cases h₂ : BicliqueAuto.Selective.solve cap (SemanticSupport.ChoiceLearning.prepareThree 1 f) with
      | some a => exact ⟨a,by simp [h₁,h₂]⟩
      | none => exact ⟨b,by simp [h₁,h₂,hf]⟩

end CanonicalResidual.Coverage.CoverageBoxV2

namespace CanonicalResidual.Coverage.BoxV2RelayContrast

open Cslib.Logic.PL ProjectionWidth ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit
open Finset

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

/-- One connected 9-by-10 row incidence graph, not a disjoint repetition of
the seven-row witness. Each of the three option lanes is a full rectangle. -/
def core : CNF Nat := (List.range 9).flatMap fun i =>
  (List.range 10).flatMap fun j => ChoiceHelly.forbidColors i (9+j) false

def rows : CNF Nat := (List.range 19).map ChoiceHelly.row
def candidate : CNF Nat := core ++ rows
def rewritten : CNF Nat := (BicliqueAuto.make candidate).getD []
def input : Input := labeled rewritten

theorem source_counts : rows.length = 19 ∧ rows.flatten.length = 57 ∧ core.length = 270 :=
  by decide +kernel

private theorem full_present : (BicliqueAuto.make candidate).isSome = true := by decide +native

theorem full_accepts : BicliqueAuto.make candidate = some rewritten := by
  have present := full_present
  cases hit : BicliqueAuto.make candidate with
  | none => simp [hit] at present
  | some g => simp [rewritten,hit]

private theorem compilers_agree : BicliqueAuto.Selective.make candidate = BicliqueAuto.make candidate :=
  by decide +native

theorem selective_accepts : BicliqueAuto.Selective.make candidate = some rewritten :=
  compilers_agree.trans full_accepts

theorem exact_projection : ∀ a, candidate.eval a = true ↔ ∃ b : Nat → Bool,
    (∀ v < BicliqueAuto.baseOf candidate, b v = a v) ∧ rewritten.eval b = true :=
  (BicliqueAuto.make_correct full_accepts).2

theorem source_model : candidate.Satisfiable :=
  ⟨fun v => if v < 27 then v % 3 == 0 else v % 3 == 1,by decide +kernel⟩

private theorem row_count : input.1.1.length = 130 := by decide +native
private theorem label_count : ((input.2.map Prod.snd).dedup).length = 114 := by decide +native

private theorem neighbors_le_all_labels (q : Input) (s : Finset (At q)) :
    (neighbors (HallProbe.colors q) s).card ≤ (q.2.map Prod.snd).toFinset.card := by
  apply card_le_card
  intro c hc
  obtain ⟨i,_,inRow⟩ := mem_biUnion.mp hc
  obtain ⟨entry,seen,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inRow)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp seen).1)

/-- The full set of the compiled rows is a Hall obstruction even though
recognition and faithful rewriting have succeeded. -/
theorem relay_requires_sixteen {cap : Nat} (hit : within input cap = true) : 16 ≤ cap := by
  have allRows : (univ : Finset (At input)).card = 130 := by
    simpa [At] using row_count
  have colorBound := neighbors_le_all_labels input (univ : Finset (At input))
  have same : (input.2.map Prod.snd).toFinset = (input.2.map Prod.snd).dedup.toFinset := by
    ext c
    simp
  rw [same,List.toFinset_card_of_nodup (List.nodup_dedup _),label_count] at colorBound
  have hall := (HallProbe.within_hall input cap).mp hit (univ : Finset (At input))
  rw [gap,allRows] at hall
  omega

theorem relay_no_answer {cap : Nat} (small : cap ≤ CoverageBoxV2.auditCap) :
    BicliqueAuto.solve cap candidate = none ∧ BicliqueAuto.Selective.solve cap candidate = none := by
  change cap ≤ 15 at small
  have no : HallProbe.Induced.solveTrim cap input = none := by
    cases h : HallProbe.Induced.solveTrim cap input with
    | none => rfl
    | some b =>
      have shape : Shape input := (BicliqueAuto.make_correct full_accepts).1
      have need := relay_requires_sixteen ((BicliqueRelay.core_returns_iff input shape cap).mp ⟨b,h⟩)
      omega
  simpa [BicliqueAuto.solve,BicliqueAuto.Selective.solve,full_accepts,selective_accepts,input] using And.intro no no

theorem contrasts_with_seven_rows :
    BicliqueAuto.make candidate = some rewritten ∧ BicliqueAuto.Selective.make candidate = some rewritten ∧
    BicliqueAuto.make BoxV2Irregular.formula = none ∧ BicliqueAuto.Selective.make BoxV2Irregular.formula = none :=
  ⟨full_accepts,selective_accepts,BoxV2Irregular.full_biclique_declines,BoxV2Irregular.selective_biclique_declines⟩

end CanonicalResidual.Coverage.BoxV2RelayContrast

#print axioms CanonicalResidual.Coverage.CoverageBoxV2.outside_fanout_none
#print axioms CanonicalResidual.Coverage.BoxV2RelayContrast.relay_requires_sixteen
#print axioms CanonicalResidual.Coverage.BoxV2RelayContrast.contrasts_with_seven_rows
