import ResidualChainResourceTicketQuotientBarrierInspections

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open LiveDemand

set_option maxHeartbeats 690000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool

theorem pad_poly (cap : Nat) : ComputableInPolyTime (pad cap) C C := by
  let shift := binary_add' (fst N B) (const (cap+3))
  let translated := map (map (shift.prod (snd N B)))
  let rest := (binary_add' (id' (encIn := N)) (const (cap+3))).prod (const (encOut := B) true)
  have row : ComputableInPolyTime (fun v : Nat => [(0,true),(1,true),(v+(cap+3),true)]) N R :=
    cons' (const (encOut := L) (0,true)) (cons' (const (encOut := L) (1,true)) (cons' rest (const [])))
  let connected := (map row).comp (CNF.computableInPolyTime_distinctVars N)
  exact listAppend' (listAppend' (const ([positive,negative] ++ padding cap)) connected) translated

def raw (cap : Nat) (f : CNF Nat) : CNF Nat := Split.encode (pad cap f)

theorem raw_poly (cap : Nat) : ComputableInPolyTime (raw cap) C C := Split.encode_poly.comp (pad_poly cap)

theorem raw_sat (cap : Nat) (f : CNF Nat) : (raw cap f).Satisfiable ↔ f.Satisfiable :=
  (Split.encode_sat (pad cap f)).trans (pad_sat cap f)

def declineCheck (cap : Nat) (f : CNF Nat) : Bool :=
  Split.shapeCheck f && (TicketQuotient.inspect cap f == none && (LiveDemand.inspect f == none &&
    (BinaryDemand.inspect f == none && (DemandTrim.inspect f == none && Lifting.inspect f == none))))

theorem declineCheck_exact (cap : Nat) (f : CNF Nat) : declineCheck cap f = true ↔
    Split.shapeCheck f = true ∧ TicketQuotient.inspect cap f = none ∧ LiveDemand.inspect f = none ∧
      BinaryDemand.inspect f = none ∧ DemandTrim.inspect f = none ∧ Lifting.inspect f = none := by
  simp only [declineCheck,Bool.and_eq_true,beq_iff_eq]

attribute [local irreducible] Split.shapeCheck TicketQuotient.inspect LiveDemand.inspect BinaryDemand.inspect
  DemandTrim.inspect Lifting.inspect in
theorem declineCheck_poly (cap : Nat) : ComputableInPolyTime (declineCheck cap) C B := by
  let top := beq (TicketQuotient.inspect_poly cap) (const none)
  let live := beq LiveDemand.inspect_poly (const none)
  let earlier := beq BinaryDemand.inspect_poly (const none)
  let short := beq DemandTrim.inspect_poly (const none)
  let lifting := beq Lifting.inspect_poly (const none)
  exact bool_and' Split.shapeCheck_poly (bool_and' top (bool_and' live (bool_and' earlier (bool_and' short lifting))))

theorem raw_declines (cap : Nat) {f : CNF Nat} (well : f.IsExactThreeDistinct) : declineCheck cap (raw cap f) = true := by
  obtain ⟨live,earlier,short,lifting⟩ := ticket_inspections_decline (cap := cap) well
  exact (declineCheck_exact cap _).mpr ⟨Split.encode_shape _ (pad_width cap well),quotient_declines well,
    live,earlier,short,lifting⟩

def UnresolvedSAT (cap : Nat) : Set (CNF Nat) := {f | declineCheck cap f = true ∧ f.Satisfiable}

def reduce (cap : Nat) (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then raw cap f else [[]]

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (raw_poly cap) (const [[]])

private theorem empty_clause_unsat : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons]

theorem reduction (cap : Nat) : PolyTimeReducible C C EUThreeSAT (UnresolvedSAT cap) := by
  refine ⟨reduce cap,reduce_poly cap,?_⟩
  intro f
  by_cases guard : EUThreeSAT.syntaxCheck f = true
  · have well := (EUThreeSAT.syntaxCheck_iff _).mp guard
    rw [reduce,ite_eq_left guard]
    exact ⟨fun h => ⟨raw_declines cap well,(raw_sat cap f).mpr h.2⟩,
      fun h => ⟨well,(raw_sat cap f).mp h.2⟩⟩
  · rw [reduce,ite_eq_right guard]
    exact ⟨fun h => (guard ((EUThreeSAT.syntaxCheck_iff f).mpr h.1)).elim,fun h => (empty_clause_unsat h.2).elim⟩

theorem unresolved_complete (cap : Nat) : NPComplete C (UnresolvedSAT cap) := by
  have back : PolyTimeReducible C C (UnresolvedSAT cap) ThreeSAT := by
    refine ⟨fun f => if declineCheck cap f then f else [[]],(declineCheck_poly cap).ite id' (const [[]]),?_⟩
    intro f
    change f ∈ UnresolvedSAT cap ↔ (if declineCheck cap f then f else [[]]) ∈ ThreeSAT
    by_cases yes : declineCheck cap f = true
    · rw [ite_eq_left yes]
      have small := ((Split.shapeCheck_exact f).mp ((declineCheck_exact cap f).mp yes).1).2.1
      exact ⟨fun h => ⟨small,h.2⟩,fun h => ⟨yes,h.2⟩⟩
    · rw [ite_eq_right yes]
      exact ⟨fun h => (yes h.1).elim,fun h => (empty_clause_unsat h.2).elim⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans (reduction cap)⟩

theorem P_eq_NP_of_unresolved_solver (cap : Nat) (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (exactOn : ∀ f, declineCheck cap f = true → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have mem : UnresolvedSAT cap ∈ P C := by
    refine mem_P.mpr ⟨fun f => declineCheck cap f && ask f,bool_and' (declineCheck_poly cap) native,?_⟩
    intro f
    rw [Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1,(exactOn f h.1).mpr h.2⟩,fun h => ⟨h.1,(exactOn f h.1).mp h.2⟩⟩
  exact (unresolved_complete cap).P_eq_NP_of_mem_P mem enc

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier
