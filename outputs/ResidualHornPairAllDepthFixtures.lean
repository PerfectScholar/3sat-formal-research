import ResidualHornPairAllDepthMinimal
import ResidualNAEClosureFixtures
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.NAE

open Cslib.Logic.PL

def fanoEdges : Hypergraph := (fanoTriples.map List.toFinset).toFinset

theorem fano_uniform : ThreeUniform fanoEdges := by
  unfold ThreeUniform
  decide +kernel

theorem fano_expands_two : LargeUnions fanoEdges 2 := by
  have check : ∀ s ∈ fanoEdges.powerset, s.Nonempty → s.card ≤ 2 →
      2 * s.card + 1 ≤ (s.biUnion id).card := by decide +kernel
  exact fun s hs => check s (Finset.mem_powerset.mpr hs)

theorem fano_fails_three : ¬ LargeUnions fanoEdges 3 := by
  intro expands
  let short : Hypergraph := {{1,2,3},{1,4,5},{2,4,6}}
  have wide := expands short (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : short.card = 3 := by decide +kernel
  have unionCount : (short.biUnion id).card = 6 := by decide +kernel
  omega

private def liftColor (a : Fin 8 → Bool) (v : Nat) : Bool :=
  if h : v < 8 then a ⟨v,h⟩ else false

theorem fano_not_colored : ¬ ∃ a, Coloring fanoEdges a := by
  have labels : ∀ e ∈ fanoEdges, ∀ v ∈ e, v < 8 := by decide +kernel
  have check : ∀ a : Fin 8 → Bool, ¬ Coloring fanoEdges (liftColor a) := by
    unfold Coloring Mixed
    decide +kernel
  rintro ⟨a,model⟩
  apply check (fun v => a v.val)
  intro e he
  obtain ⟨u,hu,v,hv,on,off⟩ := model e he
  exact ⟨u,hu,v,hv,by simpa [liftColor,labels e he u hu] using on,
    by simpa [liftColor,labels e he v hv] using off⟩

theorem fano_zero_depth_unsat_fixed :
    (∀ r ∈ encode fanoEdges, r.length = 3) ∧ ¬ (encode fanoEdges).Satisfiable ∧
    HornPair.runWith (HornPair.evidenceAt 0) (encode fanoEdges) = encode fanoEdges := by
  obtain ⟨width,unsat,falls⟩ := unsat_fixed_of_expansion 0 fano_uniform fano_expands_two fano_not_colored
  exact ⟨width,unsat,(falls 0 le_rfl).2.2⟩

theorem fano_deletion_yields_hidden_pair :
    ∃ (f : CNF Nat) (u v : Nat),
      u < v ∧ u ∈ f.vars ∧ v ∈ f.vars ∧ (∀ r ∈ f, r.length = 3) ∧
      (∀ a : Nat → Bool, f.eval a = true → a u = a v) ∧
      (∀ bit : Bool, ∃ a : Nat → Bool, f.eval a = true ∧ a u = bit ∧ a v = bit) ∧
      HornPair.evidenceAt 0 f = [] := by
  obtain ⟨f,u,v,lt,hu,hv,wide,agrees,models,stable⟩ :=
    sat_fixed_forced_of_expansion 0 fano_uniform fano_expands_two fano_not_colored
  exact ⟨f,u,v,lt,hu,hv,wide,agrees,models,(stable 0 le_rfl).1⟩

#guard (HornPair.evidenceAt 0 fano).isEmpty
#guard (HornPair.evidenceAt 1 fano).length == 42

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.fano_zero_depth_unsat_fixed
#print axioms CanonicalResidual.NAE.fano_deletion_yields_hidden_pair
#print axioms CanonicalResidual.NAE.fano_fails_three
