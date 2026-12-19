import ResidualAffineObservationRankAbsorption
import ResidualAffineObservationRankSharedStackBridge

/-! Run the certified affine absorption before the shared cut search. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Query Satisfiable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open RankOneClosure (close)

set_option maxHeartbeats 1950000
set_option maxRecDepth 13000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev O := encOption B
private abbrev Q := Shared.encQuery
private abbrev G := AffineRows.encSystem
private abbrev R := encList (encPair encNat encBool)

def finish (k cap : Nat) (q : Query) : Option Bool :=
  if q.2.isEmpty then some (XORSAT.solve q.1) else Stack.execute k cap q

theorem finish_exact {k cap : Nat} {q : Query} {b : Bool} (hit : finish k cap q = some b) :
    b = true ↔ Satisfiable q := by
  by_cases empty : q.2.isEmpty = true
  · have answer : XORSAT.solve q.1 = b := by simpa [finish,empty] using hit
    rw [← answer,XORSAT.solve_eq_true_iff]
    have nil := List.isEmpty_iff.mp empty
    simp [Satisfiable,XORSAT.Satisfiable,nil]
  · exact Stack.execute_exact (by simpa [finish,empty] using hit)

def solve (k cap : Nat) (q : Query) : Option Bool :=
  (finish k cap (close q)).orElse fun _ => Stack.execute k cap q

theorem closed_sat (q : Query) : Satisfiable (close q) ↔ Satisfiable q :=
  exists_congr (RankOneClosure.close_exact q)

theorem solve_exact {k cap : Nat} {q : Query} {b : Bool} (hit : solve k cap q = some b) :
    b = true ↔ Satisfiable q := by
  cases first : finish k cap (close q) with
  | none => exact Stack.execute_exact (by simpa [solve,first] using hit)
  | some a =>
    have same : a = b := by simpa [solve,first] using hit
    subst b
    exact (finish_exact first).trans (closed_sat q)

theorem solve_retains {k cap : Nat} {q : Query} {b : Bool} (hit : Stack.execute k cap q = some b) :
    solve k cap q = some b := by
  cases first : finish k cap (close q) with
  | none => simp [solve,first,hit]
  | some a =>
    have equal : a = b := Bool.eq_iff_iff.mpr
      (((finish_exact first).trans (closed_sat q)).trans (Stack.execute_exact hit).symm)
    simp [solve,first,equal]

theorem solve_of_cleared {k cap : Nat} {q : Query} (empty : (close q).2 = [])
    (yes : Satisfiable q) : solve k cap q = some true := by
  obtain ⟨a,ha,_⟩ := (closed_sat q).mpr yes
  have result : XORSAT.solve (close q).1 = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩
  simp [solve,finish,empty,result]

attribute [local irreducible] Stack.execute XORSAT.solve in
theorem finish_poly (k cap : Nat) : ComputableInPolyTime (finish k cap) Q O := by
  have rows : ComputableInPolyTime (fun q : Query => q.2) Q (encList R) := snd G encCNF
  let empty := (listIsEmpty' R).comp rows
  let direct := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G encCNF))
  exact empty.ite direct (Stack.execute_native k cap)

attribute [local irreducible] finish close Stack.execute in
theorem solve_poly (k cap : Nat) : ComputableInPolyTime (solve k cap) Q O := by
  let first := (finish_poly k cap).comp RankOneClosure.close_poly
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (Stack.execute_native k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : finish k cap (close q) <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared (encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

attribute [local irreducible] ComputableInPolyTime

def solve (k cap : Nat) (f : CNF Nat) : Option Bool :=
  PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve k cap (query f)

theorem solve_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : solve k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve_exact hit).trans (query_exact f)

theorem solve_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : SharedStack.solve k cap f = some b) :
    solve k cap f = some b :=
  PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve_retains hit

theorem solve_of_cleared {k cap : Nat} {f : CNF Nat} (positive : f ∈ ThreeSAT)
    (empty : (RankOneClosure.close (query f)).2 = []) : solve k cap f = some true :=
  PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve_of_cleared empty ((query_exact f).mpr positive)

attribute [local irreducible] PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve query in
theorem solve_poly (k cap : Nat) : ComputableInPolyTime (solve k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.solve_poly k cap).comp query_poly

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed