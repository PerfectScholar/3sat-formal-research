import ResidualCNFParityEliminationIsolatedTrianglesNative
import ResidualCNFParityEliminationWidthTwoImageNative

/-! Transfer isolated-support hardness to successful outputs of the raw CNF compiler. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PhaseJoin.Cofactor (Assignment)

def ReindexedSupports (g : ParityCNF) : Prop := ∀ row ∈ g, ∀ l ∈ row,
  (∃ v, l.1.Perm [freeName (sourceName v)]) ∨
  ∃ i names, names ∈ supports i ∧ l.1.Perm (names.map freeName)

theorem reindexed_ports_distinct {i j s t : Nat} (hs : 0 < s ∧ s < 4) (ht : 0 < t ∧ t < 4)
    (equal : freeName (port i s) = freeName (port j t)) : i = j ∧ s = t :=
  ports_distinct hs ht (freeName_injective equal)

theorem reindexed_port_not_source (i slot v : Nat) (valid : 0 < slot ∧ slot < 4) :
    freeName (port i slot) ≠ freeName (sourceName v) :=
  fun equal => port_not_source i slot v valid (freeName_injective equal)

theorem recompile_scope {g : ParityCNF} (shape : Shape g) (isolated : IsolatedSupports g) :
    ReindexedSupports (recompile g) := by
  rw [recompile_eq shape,materialize_compiled_rows shape]
  intro row used l seen
  obtain ⟨original,inBody,rfl⟩ := List.mem_map.mp used
  obtain ⟨test,inRow,rfl⟩ := List.mem_map.mp seen
  have perm := materialize_support_perm shape inBody inRow
  rcases isolated original inBody test inRow with ⟨v,exactName⟩ | ⟨i,inTriangle⟩
  · exact Or.inl ⟨v,by simpa only [exactName,List.map_cons,List.map_nil] using perm⟩
  · exact Or.inr ⟨i,test.1,inTriangle,perm⟩

def reduceToImage (f : CNF Nat) : ParityCNF := recompile (reduceThree f)

theorem reduceToImage_poly : ComputableInPolyTime reduceToImage encCNF encParityCNF :=
  recompile_poly.comp reduceThree_poly

theorem reduceToImage_sat (f : CNF Nat) :
    (∃ a : Assignment, parityEval (reduceToImage f) a = true) ↔ f ∈ ThreeSAT :=
  (recompile_sat (reduceThree_shape f)).trans (reduceThree_sat f)

def ReachedIsolated (g : ParityCNF) : Prop := ReachedShort g ∧ ReindexedSupports g

theorem reduceToImage_isolated (f : CNF Nat) : ReachedIsolated (reduceToImage f) :=
  ⟨recompile_short (reduceThree_shape f), recompile_scope (reduceThree_shape f) (reduceThree_scope f)⟩

def CompiledIsolatedSAT : Set ParityCNF := {g | ReachedIsolated g ∧ ∃ a : Assignment, parityEval g a = true}

theorem compiledIsolatedSAT_hard : NPHard encParityCNF CompiledIsolatedSAT :=
  ThreeSAT_npHard.trans ⟨reduceToImage,reduceToImage_poly,fun f =>
    ⟨fun sat => ⟨reduceToImage_isolated f,(reduceToImage_sat f).mpr sat⟩,
      fun sat => (reduceToImage_sat f).mp sat.2⟩⟩

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.recompile_scope
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.compiledIsolatedSAT_hard
