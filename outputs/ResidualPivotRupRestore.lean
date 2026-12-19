import ResidualPivotRupChunks

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

def checkRestore (encode decode : Nat → Nat) (packed : Mask) (original : KernelRup.Row) : Bool :=
  original.all (fun l => decode (encode l.1) == l.1) &&
    (ofRow (original.map (rename encode)) == packed)

theorem checkRestore_sound {encode decode : Nat → Nat} {packed : Mask} {original : KernelRup.Row}
    (checked : checkRestore encode decode packed original = true) : Restores decode packed original := by
  obtain ⟨inverse, same⟩ := Bool.and_eq_true_iff.mp checked
  have packedEq : ofRow (original.map (rename encode)) = packed := beq_iff_eq.mp same
  rw [← packedEq]
  exact restores_of_inverse encode decode original (fun l used =>
    beq_iff_eq.mp (List.all_eq_true.mp inverse l used))

def alignmentIds (start : Nat) (steps : List Step) : List Nat :=
  ((List.range' start steps.length) ++ (imports steps).filter (fun j => j < start)).eraseDups

def checkAlignment (encode decode : Nat → Nat) (db : Database) (original : RupChunks.Database)
    (start : Nat) (steps : List Step) : Bool :=
  (alignmentIds start steps).all fun j => checkRestore encode decode (db j) (original j)

theorem checkedChunk_advances {encode decode : Nat → Nat} {db : Database} {original : RupChunks.Database}
    {start : Nat} {steps : List Step} (localPass : checkChunk db start steps = true)
    (rowsAgree : checkAlignment encode decode db original start steps = true) :
    Advances original start (start + steps.length) := by
  apply packedChunk_advances localPass
  · intro j early used
    apply checkRestore_sound (List.all_eq_true.mp rowsAgree j ?_)
    apply List.mem_eraseDups.mpr
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨used, decide_eq_true early⟩)
  · intro j lower upper
    apply checkRestore_sound (List.all_eq_true.mp rowsAgree j ?_)
    apply List.mem_eraseDups.mpr
    exact List.mem_append_left _ (List.mem_range'_1.mpr ⟨lower, upper⟩)

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup.checkedChunk_advances
