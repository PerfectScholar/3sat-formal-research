import ResidualThreeLiteralClosureNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

def checked (f : CNF Nat) : Bool × CNF Nat := AffineFeedback.board (ThreeLiteralClosure.closure f)

def attemptCNF (f : CNF Nat) : Option Bool := AffineFeedback.use f (checked f)

theorem checked_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (checked f).1 = true ∧ (checked f).2.eval a = true := by
  have enriched := (ThreeLiteralClosure.enrich_exact f a).mpr model
  rw [ThreeLiteralClosure.enrich,CNF.eval_append,Bool.and_eq_true] at enriched
  exact AffineFeedback.board_sound enriched.2

theorem checked_width (f : CNF Nat) : ∀ r ∈ (checked f).2,r.length ≤ 2 :=
  AffineFeedback.board_width _

attribute [local irreducible] checked TwoSAT.solve LocalRelations.normalFor AutarkyEntry.attemptCNF in
theorem attemptCNF_sound {f : CNF Nat} {b : Bool} (out : attemptCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  cases alive : (checked f).1 with
  | false =>
    have no : ¬ f.Satisfiable := fun ⟨a,yes⟩ => Bool.false_ne_true (alive.symm.trans (checked_sound yes).1)
    have eq : false = b := Option.some.inj (by simpa [attemptCNF,AffineFeedback.use,alive] using out)
    simp [← eq,no]
  | true =>
    cases binary : TwoSAT.solve (checked f).2 with
    | false =>
      have no : ¬ f.Satisfiable := by
        rintro ⟨a,ha⟩
        have yes := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨checked_width f,⟨a,(checked_sound ha).2⟩⟩
        exact Bool.false_ne_true (binary.symm.trans yes)
      have eq : false = b := Option.some.inj (by
        simpa [attemptCNF,AffineFeedback.use,LocalRelations.useBoard,alive,binary] using out)
      simp [← eq,no]
    | true =>
      have result : AutarkyEntry.attemptCNF (LocalRelations.normalFor f (checked f).2) = some b := by
        simpa [attemptCNF,AffineFeedback.use,LocalRelations.useBoard,alive,binary] using out
      exact (AutarkyEntry.attemptCNF_sound result).trans (AffineFeedback.normalFor_sat (checked_width f)
        (fun _ yes => (checked_sound yes).2))

def attempt (q : Query) : Option Bool := attemptCNF (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {q : Query} {b : Bool} (out : attempt q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (AffineFeedback.solve limit cap q) some

attribute [local irreducible] attempt AffineFeedback.solve in
theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt q with
  | none => exact AffineFeedback.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have same := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact same ▸ attempt_sound first

attribute [local irreducible] attempt AffineFeedback.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (old : AffineFeedback.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases first : attempt q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (AffineFeedback.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev G := encPair B C

theorem checked_poly : ComputableInPolyTime checked C G :=
  AffineFeedback.board_poly.comp ThreeLiteralClosure.closure_poly

attribute [local irreducible] AffineFeedback.use checked in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O :=
  (AffineFeedback.use_poly.comp (id'.prod checked_poly)).of_enc_eq (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have first : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact (attemptCNF_poly.comp first).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt AffineFeedback.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (AffineFeedback.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution

