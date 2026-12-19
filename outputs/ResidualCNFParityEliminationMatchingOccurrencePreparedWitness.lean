import ResidualCNFParityEliminationMatchingOccurrenceWitness

/-! A chosen true slot for each original clause and an original assignment
specify exactly one prepared compatible witness. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

private def relabelRows {V W : Type} (f : CNF V) (name : V → W) :
    Fin f.length ≃ Fin (f.relabel name).length :=
  finCongr (by simp [CNF.relabel])

private theorem relabel_slot_count {V W : Type} (f : CNF V) (name : V → W) (i : Fin f.length) :
    (f.relabel name)[(relabelRows f name i).val].length = f[i.val].length := by
  change ((f.map (Clause.relabel name))[i.val]).length = _
  simp [Clause.relabel]

def pullSlotsEquiv {V W : Type} (f : CNF V) (name : V → W) : Positions (f.relabel name) ≃ Positions f :=
  let rows := relabelRows f name
  (Equiv.piCongrLeft' (fun i : Fin (f.relabel name).length => Fin (f.relabel name)[i.val].length)
    rows.symm).trans (Equiv.piCongrRight (fun i : Fin f.length => finCongr (relabel_slot_count f name i)))

theorem pullSlotsEquiv_apply {V W : Type} (f : CNF V) (name : V → W) (p : Positions (f.relabel name)) :
    pullSlotsEquiv f name p = pullSlots f name p := rfl

theorem pullSlots_compatibility {V W : Type} (f : CNF V) (name : V → W)
    (inj : Function.Injective name) (p : Positions (f.relabel name)) :
    CompatibleSlots f (pullSlotsEquiv f name p) ↔ CompatibleSlots (f.relabel name) p := by
  rw [pullSlotsEquiv_apply]
  refine ⟨?_,pullSlots_compatible f name⟩
  intro h i j eq
  obtain ⟨u,rfl⟩ := (relabelRows f name).surjective i
  obtain ⟨v,rfl⟩ := (relabelRows f name).surjective j
  have atU : selected p (relabelRows f name u) = Prod.map name id (selected (pullSlots f name p) u) :=
    pullSlots_reads f name p u
  have atV : selected p (relabelRows f name v) = Prod.map name id (selected (pullSlots f name p) v) :=
    pullSlots_reads f name p v
  rw [atU,atV] at eq ⊢
  exact h u v (inj eq)

private theorem cast_compatible {V : Type} {f g : CNF V} (equal : f = g) (p : Positions f) :
    CompatibleSlots g ((Equiv.cast (congrArg (fun r : CNF V => Positions r) equal)) p) ↔ CompatibleSlots f p := by
  cases equal
  rfl

noncomputable def decodePrepared {f : CNF Nat} (width : WidthThree f) :
    MenuPicks (boundedImage f) ≃ Positions f.toThreeOccurrence :=
  ((slotsToMenus (split_bounds f).1).symm.trans
    (Equiv.cast (congrArg (fun r : CNF Nat => Positions r) (numbered_split width)))).trans
    (pullSlotsEquiv f.toThreeOccurrence ThreeSATThree.numberCopy)

theorem decodePrepared_compatibility {f : CNF Nat} (width : WidthThree f) (p : MenuPicks (boundedImage f)) :
    CompatibleSlots f.toThreeOccurrence (decodePrepared width p) ↔ CompatibleMenus (boundedImage f) p := by
  let w := (split_bounds f).1
  let lift := (slotsToMenus w).symm p
  let transport := numbered_split width
  let move := (Equiv.cast (congrArg (fun r : CNF Nat => Positions r) transport)) lift
  change CompatibleSlots f.toThreeOccurrence (pullSlotsEquiv _ _ move) ↔ _
  exact (pullSlots_compatibility f.toThreeOccurrence ThreeSATThree.numberCopy
    ThreeSATThree.numberCopy_injective move).trans
      ((cast_compatible transport lift).trans ((slotsToMenus_compatible w lift).symm.trans (by
        rw [(slotsToMenus w).apply_symm_apply p]
        rfl)))

theorem prepared_witness_recovers {f : CNF Nat} (width : WidthThree f)
    {p : MenuPicks (boundedImage f)} (compatible : CompatibleMenus (boundedImage f) p) :
    ∃ a : Nat → Bool,
      SlotAgreement f (prefixPositions f (decodePrepared width p)) a ∧
      SlotAgreement f.toThreeOccurrence (decodePrepared width p) (a ∘ Prod.fst) ∧
      ∀ b : Nat → Bool, SlotAgreement f.toThreeOccurrence (decodePrepared width p) (b ∘ Prod.fst) →
        ∀ v ∈ f.vars, a v = b v := by
  obtain ⟨a,full,original⟩ := split_witness_recovers ((decodePrepared_compatibility width p).mpr compatible)
  exact ⟨a,original,full,fun _ fit => recovered_assignment_unique full fit⟩

theorem unique_prepared_witness {f : CNF Nat} (width : WidthThree f) {original : Positions f}
    {a : Nat → Bool} (truth : SlotAgreement f original a) :
    ∃! p : MenuPicks (boundedImage f), CompatibleMenus (boundedImage f) p ∧
      prefixPositions f (decodePrepared width p) = original ∧
      SlotAgreement f.toThreeOccurrence (decodePrepared width p) (a ∘ Prod.fst) := by
  obtain ⟨full,⟨kept,fit⟩,unique⟩ := unique_witness_extension truth
  let p := (decodePrepared width).symm full
  have decoded : decodePrepared width p = full := (decodePrepared width).apply_symm_apply full
  refine ⟨p,⟨?_,decoded.symm ▸ kept,decoded.symm ▸ fit⟩,?_⟩
  · apply (decodePrepared_compatibility width p).mp
    rw [decoded]
    exact slots_agreement_iff.mpr ⟨_,fit⟩
  · rintro other ⟨_,prefixMatch,agreement⟩
    exact (decodePrepared width).injective ((unique _ ⟨prefixMatch,agreement⟩).trans decoded.symm)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
