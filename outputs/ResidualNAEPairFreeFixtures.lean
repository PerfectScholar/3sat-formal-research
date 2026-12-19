import ResidualNAEPairFreeNative

namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL

private def ordered : CNF Nat := Executable.print (inputs 196, 196)
private def reversed : CNF Nat := ordered.reverse

#guard locate ordered = some (0, 14)
#guard locate reversed = none
#guard pairPresent reversed

example : ∀ r ∈ ordered, Covers reversed r := by
  intro r hr
  exact ⟨r, (List.reverse_perm ordered).mem_iff.mpr hr, fun _ h => h⟩

-- Both short clauses subsume a complementary pattern despite unequal supports.
#guard pairPresent ([[(2^80, true)], [(2^81, false)]] : CNF Nat)

private def sparse : CNF Nat := [[(2^80, true), (2^81, false)], [], [(2^80, false)]]

#guard !pairPresent (reducePairFree sparse).1
#guard !pairPresent (reducePairFree sparse).1.reverse

example : prepare (reducePairFree sparse).1.reverse = (reducePairFree sparse).1.reverse := by
  apply prepare_eq_of_pairFree
  apply pairFree_of_clause_views (reducePairFree sparse).2.2
  intro r hr
  exact ⟨r, (List.reverse_perm _).mem_iff.mp hr, fun _ h => h⟩

end CanonicalResidual.NAEChain.Rewrite
