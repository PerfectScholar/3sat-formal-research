import ResidualTrieRupChunks

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

def extendRows (prior : RupChunks.Database) (cut : Nat) (added : RowTree) : RupChunks.Database :=
  fun id => if id < cut then prior id else added.get id

theorem extendRows_below {prior : RupChunks.Database} {cut : Nat} {added : RowTree}
    {id : Nat} (before : id < cut) : extendRows prior cut added id = prior id := by
  simp [extendRows, before]

theorem checked_extension {prior : RupChunks.Database} {cut stop : Nat} {added : RowTree}
    {a : Nat → Bool} (old : ∀ id < cut, KernelRup.Holds a (prior id))
    (checked : PivotRup.Advances (extendRows prior cut added) cut stop) :
    ∀ id < stop, KernelRup.Holds a (extendRows prior cut added id) := by
  apply checked a
  intro id before
  rw [extendRows_below before]
  exact old id before

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.checked_extension
