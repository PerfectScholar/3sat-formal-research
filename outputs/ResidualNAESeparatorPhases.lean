import ResidualNAESeparatorParity

/-! Global colour complementation identifies pairs of boundary assignments. -/
namespace CanonicalResidual.NAE

private theorem complement_bit {boundary bits : Finset Nat} {v : Nat} (on : v ∈ boundary) :
    decide (v ∈ boundary \ bits) = !decide (v ∈ bits) := by
  by_cases set : v ∈ bits <;> simp [Finset.mem_sdiff,on,set]

theorem residual_complement (edges : Hypergraph) (boundary bits : Finset Nat) :
    CanonicalResidual.Sat (BatchSeparators.residual (colourKey edges) boundary bits) ↔
      CanonicalResidual.Sat (BatchSeparators.residual (colourKey edges) boundary (boundary \ bits)) := by
  rw [residual_iff_boundary,residual_iff_boundary]
  constructor <;> rintro ⟨a,agree,model⟩
  · refine ⟨fun v => !a v,?_,complement_colouring model⟩
    intro v on
    simp only [agree v on,complement_bit (bits := bits) on]
  · refine ⟨fun v => !a v,?_,complement_colouring model⟩
    intro v on
    simp only [agree v on,complement_bit (bits := bits) on,Bool.not_not]

def anchored (boundary : Finset Nat) (v : Nat) : Finset (Finset Nat) :=
  ((boundary.erase v).powerset).image (insert v)

theorem mem_anchored {boundary bits : Finset Nat} {v : Nat} (on : v ∈ boundary) :
    bits ∈ anchored boundary v ↔ bits ⊆ boundary ∧ v ∈ bits := by
  constructor
  · intro present
    obtain ⟨rest,allowed,rfl⟩ := Finset.mem_image.mp present
    have sub := (Finset.mem_powerset.mp allowed).trans (Finset.erase_subset _ _)
    refine ⟨?_,Finset.mem_insert_self _ _⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact on
    · exact sub hu
  · rintro ⟨sub,selected⟩
    refine Finset.mem_image.mpr ⟨bits.erase v,Finset.mem_powerset.mpr ?_,Finset.insert_erase selected⟩
    intro u hu
    obtain ⟨different,inBits⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨different,sub inBits⟩

theorem anchored_card {boundary : Finset Nat} {v : Nat} (on : v ∈ boundary) :
    (anchored boundary v).card = 2^(boundary.card-1) := by
  have injective : Set.InjOn (insert v) (↑((boundary.erase v).powerset) : Set (Finset Nat)) := by
    intro a ha b hb same
    have absent {s : Finset Nat} (listed : s ∈ (boundary.erase v).powerset) : v ∉ s := by
      intro present
      exact (Finset.notMem_erase _ _) (Finset.mem_powerset.mp listed present)
    have erased := congrArg (fun s : Finset Nat => s.erase v) same
    simpa only [Finset.erase_insert (absent ha),Finset.erase_insert (absent hb)] using erased
  rw [anchored,Finset.card_image_of_injOn injective,Finset.card_powerset,Finset.card_erase_of_mem on]

theorem sat_iff_anchored (edges : Hypergraph) {boundary : Finset Nat} {v : Nat} (on : v ∈ boundary) :
    CanonicalResidual.Sat (colourKey edges) ↔
      ∃ bits ∈ anchored boundary v, CanonicalResidual.Sat (BatchSeparators.residual (colourKey edges) boundary bits) := by
  rw [BatchSeparators.sat_iff_assignments (colourKey edges) boundary]
  constructor
  · rintro ⟨bits,allowed,sat⟩
    by_cases set : v ∈ bits
    · exact ⟨bits,(mem_anchored on).mpr ⟨Finset.mem_powerset.mp allowed,set⟩,sat⟩
    · exact ⟨boundary \ bits,(mem_anchored on).mpr ⟨Finset.sdiff_subset,Finset.mem_sdiff.mpr ⟨on,set⟩⟩,
        (residual_complement edges boundary bits).mp sat⟩
  · rintro ⟨bits,allowed,sat⟩
    exact ⟨bits,Finset.mem_powerset.mpr ((mem_anchored on).mp allowed).1,sat⟩

def solveAnchoredBoundary (k cap fuel : Nat) (f : CanonicalResidual.Key)
    (boundary : Finset Nat) (v : Nat) : Bool :=
  decide (∃ bits ∈ anchored boundary v,
    let child := BatchSeparators.residual f boundary bits
    (∅ : CanonicalResidual.Row) ∉ child ∧
      ∀ S ∈ Components.blocks child, BatchSeparators.solvePiece k cap fuel (Components.part child S) = true)

theorem solveAnchoredBoundary_eq (k cap fuel : Nat) (edges : Hypergraph)
    {boundary : Finset Nat} {v : Nat} (on : v ∈ boundary)
    (picked : BatchSeparators.choose (colourKey edges) k = some boundary) :
    solveAnchoredBoundary k cap fuel (colourKey edges) boundary v =
      BatchSeparators.solvePiece k cap (fuel+1) (colourKey edges) := by
  apply Bool.eq_iff_iff.mpr
  rw [BatchSeparators.solvePiece,picked]
  simp only [solveAnchoredBoundary,decide_eq_true_eq,BatchSeparators.solvePiece_correct,← Components.sat_iff]
  exact (sat_iff_anchored edges on).symm.trans (BatchSeparators.sat_iff_assignments _ _)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.residual_complement
#print axioms CanonicalResidual.NAE.anchored_card
#print axioms CanonicalResidual.NAE.solveAnchoredBoundary_eq
