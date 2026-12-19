import ResidualChainResourceTicketCoveredLinear
import ResidualLinearNonHornPadding

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open LiveDemand
open LinearNonHornPadding (planted)

set_option maxHeartbeats 810000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool

theorem planted_poly (cap : Nat) : ComputableInPolyTime (planted cap) C C := by
  let shift := binary_add' (fst N B) (const (9*(cap+1)))
  let relabel := map (map (shift.prod (snd N B)))
  exact listAppend' (const ((List.range (cap+1)).flatMap LinearNonHornPadding.tile)) relabel

def raw (cap : Nat) (f : CNF Nat) : CNF Nat := Barrier.raw cap (planted cap f)

theorem raw_poly (cap : Nat) : ComputableInPolyTime (raw cap) C C := (Barrier.raw_poly cap).comp (planted_poly cap)

theorem raw_sat (cap : Nat) (f : CNF Nat) : (raw cap f).Satisfiable ↔ f.Satisfiable :=
  (Barrier.raw_sat cap (planted cap f)).trans (LinearNonHornPadding.planted_sat cap f)

def declineCheck (cap : Nat) (f : CNF Nat) : Bool := Barrier.declineCheck cap f &&
  (AutarkyRecovery.inspect cap f == none && (PivotProjection.inspect cap f == none && (CoveredProjection.inspect cap f == none)))

theorem declineCheck_exact (cap : Nat) (f : CNF Nat) : declineCheck cap f = true ↔
    Barrier.declineCheck cap f = true ∧ AutarkyRecovery.inspect cap f = none ∧
      PivotProjection.inspect cap f = none ∧ CoveredProjection.inspect cap f = none := by
  simp only [declineCheck,Bool.and_eq_true,beq_iff_eq]

attribute [local irreducible] Barrier.declineCheck AutarkyRecovery.inspect PivotProjection.inspect CoveredProjection.inspect in
theorem declineCheck_poly (cap : Nat) : ComputableInPolyTime (declineCheck cap) C B := by
  let reciprocal := beq (AutarkyRecovery.inspect_poly cap) (const none)
  let silent := beq (PivotProjection.inspect_poly cap) (const none)
  let covered := beq (CoveredProjection.inspect_poly cap) (const none)
  exact bool_and' (Barrier.declineCheck_poly cap) (bool_and' reciprocal (bool_and' silent covered))

theorem raw_declines (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) (both : PureSweep.BothSigns f) :
    declineCheck cap (raw cap f) = true := by
  apply (declineCheck_exact cap _).mpr
  exact all_inspections_decline (LinearNonHornPadding.planted_linear cap shape) (LinearNonHornPadding.planted_both cap both)
    (LinearNonHornPadding.planted_over_cap cap f) (LinearNonHornPadding.planted_not_horn cap f)

def UnresolvedSAT (cap : Nat) : Set (CNF Nat) := {f | declineCheck cap f = true ∧ f.Satisfiable}

theorem reduction (cap : Nat) :
    PolyTimeReducible DenseLinearPadding.encFixed C DenseLinearPadding.fixedSAT (UnresolvedSAT cap) := by
  have eraseProof : ComputableInPolyTime (fun p : DenseLinearPadding.Fixed => p.1) DenseLinearPadding.encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  refine ⟨fun p => raw cap p.1,(raw_poly cap).comp eraseProof,?_⟩
  intro p
  exact ⟨fun h => ⟨raw_declines cap p.2.1 p.2.2.2,(raw_sat cap p.1).mpr h⟩,fun h => (raw_sat cap p.1).mp h.2⟩

private theorem empty_clause_unsat : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons]

theorem unresolved_complete (cap : Nat) : NPComplete C (UnresolvedSAT cap) := by
  have back : PolyTimeReducible C C (UnresolvedSAT cap) ThreeSAT := by
    refine ⟨fun f => if declineCheck cap f then f else [[]],(declineCheck_poly cap).ite id' (const [[]]),?_⟩
    intro f
    change f ∈ UnresolvedSAT cap ↔ (if declineCheck cap f then f else [[]]) ∈ ThreeSAT
    by_cases yes : declineCheck cap f = true
    · rw [ite_eq_left yes]
      have previous := (Barrier.declineCheck_exact cap f).mp ((declineCheck_exact cap f).mp yes).1
      have small := ((Split.shapeCheck_exact f).mp previous.1).2.1
      exact ⟨fun h => ⟨small,h.2⟩,fun h => ⟨yes,h.2⟩⟩
    · rw [ite_eq_right yes]
      exact ⟨fun h => (yes h.1).elim,fun h => (empty_clause_unsat h.2).elim⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,DenseLinearPadding.fixed_hard.trans (reduction cap)⟩

theorem P_eq_NP_of_unresolved_solver (cap : Nat) (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (exactOn : ∀ f, declineCheck cap f = true → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have mem : UnresolvedSAT cap ∈ P C := by
    refine mem_P.mpr ⟨fun f => declineCheck cap f && ask f,bool_and' (declineCheck_poly cap) native,?_⟩
    intro f
    rw [Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1,(exactOn f h.1).mpr h.2⟩,fun h => ⟨h.1,(exactOn f h.1).mp h.2⟩⟩
  exact (unresolved_complete cap).P_eq_NP_of_mem_P mem enc

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear
