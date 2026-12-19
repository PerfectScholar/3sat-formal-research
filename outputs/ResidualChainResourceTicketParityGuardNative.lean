import ResidualChainResourceTicketParityGuardImage

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open LiveDemand

set_option maxHeartbeats 750000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem base_poly : ComputableInPolyTime base N N := binary_mul' (const 3) id'

private theorem row_poly (a b c : Bool) :
    ComputableInPolyTime (fun v => row (base v) (base v+1) (base v+2) a b c) N R := by
  let first := base_poly.prod (const (encOut := B) a)
  let second := (binary_add' base_poly (const 1)).prod (const (encOut := B) b)
  let third := (binary_add' base_poly (const 2)).prod (const (encOut := B) c)
  exact cons' first (cons' second (cons' third (const [])))

theorem guard_poly : ComputableInPolyTime guard N C :=
  cons' (row_poly false false false) (cons' (row_poly false true true)
    (cons' (row_poly true false true) (cons' (row_poly true true false) (const []))))

theorem guarded_poly (cap : Nat) : ComputableInPolyTime (guarded cap) C C := by
  let names := listAppend' (CNF.computableInPolyTime_distinctVars N) (const (List.range (cap+1)))
  let expand : ComputableInPolyTime
      (fun f : CNF Nat => ((f.distinctVars ++ List.range (cap+1)).map guard).flatten) C C :=
    (flatten R).comp ((map guard_poly).comp names)
  let source : ComputableInPolyTime (List.map (List.map (fun l : Literal Nat => (base l.1,l.2)))) C C :=
    map (map ((base_poly.comp (fst N B)).prod (snd N B)))
  have relabel (r : Clause Nat) : r.relabel base = r.map (fun l => (base l.1,l.2)) := by
    apply List.map_congr_left
    rintro ⟨v,b⟩ _
    rfl
  exact (listAppend' source expand).of_enc_eq (fun (f : CNF Nat) => by
    simp only [guarded,CNF.relabel,List.flatMap_def]
    have mapped : f.map (Clause.relabel base) = f.map (List.map (fun l => (base l.1,l.2))) :=
      List.map_congr_left (fun r _ => relabel r)
    exact congrArg C (congrArg (· ++ ((f.distinctVars ++ List.range (cap+1)).map guard).flatten) mapped))

def rawGuarded (cap : Nat) (f : CNF Nat) : CNF Nat := Barrier.raw cap (guarded cap f)

theorem rawGuarded_poly (cap : Nat) : ComputableInPolyTime (rawGuarded cap) C C :=
  (Barrier.raw_poly cap).comp (guarded_poly cap)

theorem rawGuarded_sat (cap : Nat) (f : CNF Nat) : (rawGuarded cap f).Satisfiable ↔ f.Satisfiable :=
  (Barrier.raw_sat cap (guarded cap f)).trans (guarded_sat cap f)

attribute [local irreducible] prepare in
theorem reduced_exact {cap : Nat} {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    AutarkyRecovery.reduce (rawGuarded cap f) = AutarkyRecovery.payload cap (guarded cap f) := by
  rw [rawGuarded,AutarkyRecovery.reduce,AutarkyRecovery.closure_recovers_payload (guarded_exact well),payload_fixed well]

attribute [local irreducible] AutarkyRecovery.reduce rawGuarded Orientation.decideHorn in
theorem recovery_declines {cap : Nat} {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    AutarkyRecovery.inspect cap (rawGuarded cap f) = none := by
  have over : cap < (AutarkyRecovery.reduce (rawGuarded cap f)).distinctVars.length := by
    rw [reduced_exact well]
    exact payload_over_cap well
  have no : ¬ Orientation.Renamable (AutarkyRecovery.reduce (rawGuarded cap f)) := by
    rw [reduced_exact well]
    exact payload_not_horn cap f
  have absent : Orientation.decideHorn (AutarkyRecovery.reduce (rawGuarded cap f)) = none := by
    cases h : Orientation.decideHorn (AutarkyRecovery.reduce (rawGuarded cap f)) with
    | none => rfl
    | some b => exact (no ((Orientation.decideHorn_spec _ b).mp h).1).elim
  simp [AutarkyRecovery.inspect,terminal,Nat.not_le_of_gt over,absent]

def declineCheck (cap : Nat) (f : CNF Nat) : Bool :=
  Barrier.declineCheck cap f && (AutarkyRecovery.inspect cap f == none)

theorem declineCheck_exact (cap : Nat) (f : CNF Nat) : declineCheck cap f = true ↔
    Barrier.declineCheck cap f = true ∧ AutarkyRecovery.inspect cap f = none := by
  simp [declineCheck]

attribute [local irreducible] Barrier.declineCheck AutarkyRecovery.inspect in
theorem declineCheck_poly (cap : Nat) : ComputableInPolyTime (declineCheck cap) C B :=
  bool_and' (Barrier.declineCheck_poly cap) (beq (AutarkyRecovery.inspect_poly cap) (const none))

theorem raw_declines (cap : Nat) {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    declineCheck cap (rawGuarded cap f) = true :=
  (declineCheck_exact cap _).mpr ⟨Barrier.raw_declines cap (guarded_exact well),recovery_declines well⟩

def UnresolvedSAT (cap : Nat) : Set (CNF Nat) := {f | declineCheck cap f = true ∧ f.Satisfiable}

def reduce (cap : Nat) (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then rawGuarded cap f else [[]]

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (rawGuarded_poly cap) (const [[]])

private theorem empty_clause_unsat : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons]

theorem reduction (cap : Nat) : PolyTimeReducible C C EUThreeSAT (UnresolvedSAT cap) := by
  refine ⟨reduce cap,reduce_poly cap,?_⟩
  intro f
  by_cases check : EUThreeSAT.syntaxCheck f = true
  · have well := (EUThreeSAT.syntaxCheck_iff _).mp check
    rw [reduce,ite_eq_left check]
    exact ⟨fun h => ⟨raw_declines cap well,(rawGuarded_sat cap f).mpr h.2⟩,
      fun h => ⟨well,(rawGuarded_sat cap f).mp h.2⟩⟩
  · rw [reduce,ite_eq_right check]
    exact ⟨fun h => (check ((EUThreeSAT.syntaxCheck_iff f).mpr h.1)).elim,fun h => (empty_clause_unsat h.2).elim⟩

theorem unresolved_complete (cap : Nat) : NPComplete C (UnresolvedSAT cap) := by
  have back : PolyTimeReducible C C (UnresolvedSAT cap) ThreeSAT := by
    refine ⟨fun f => if declineCheck cap f then f else [[]],(declineCheck_poly cap).ite id' (const [[]]),?_⟩
    intro f
    change f ∈ UnresolvedSAT cap ↔ (if declineCheck cap f then f else [[]]) ∈ ThreeSAT
    by_cases yes : declineCheck cap f = true
    · rw [ite_eq_left yes]
      have past := (Barrier.declineCheck_exact cap f).mp ((declineCheck_exact cap f).mp yes).1
      have small := ((Split.shapeCheck_exact f).mp past.1).2.1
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

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards
