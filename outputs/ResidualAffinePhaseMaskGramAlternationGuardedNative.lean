import ResidualAffinePhaseMaskGramAlternationGuarded

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)

set_option maxHeartbeats 1650000

private abbrev Q := encQuery
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev T := encTable
private abbrev A := encPair Q N
private abbrev O := encOption T
private abbrev Result := encOption B

theorem slice_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => slice p.1 p.2 b) A Q := by
  let body := (fst Q N).snd'
  let lit := (snd Q N).prod (const b (encOut := B))
  exact ((pinState_poly b).fst').prod (TwoTerminal.restrict_poly.comp (body.prod lit))

theorem normalizeSlice_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => normalizeSlice p.1 p.2 b) A Q :=
  RankOneClosure.close_poly.comp (Implication.strengthen_poly.comp (slice_poly b))

theorem terminal_poly : ComputableInPolyTime terminal Q (encOption G) := by
  let board := fst G C
  have empty : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B := by fun_prop
  have dead := bool_not.comp (XORSAT.computableInPolyTime_solve.comp board)
  have test := bool_or' (empty.comp (snd G C)) dead
  exact test.ite ((optionSome G).comp board) (const none)

theorem phase_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => phase p.1 p.2 b) A (encOption G) :=
  terminal_poly.comp (normalizeSlice_poly b)

private theorem pair_poly :
    ComputableInPolyTime (fun p : Equations × Equations => pair p.1 p.2) (encPair G G) T := by
  let one := const (1 : Int) (encOut := I) (encIn := encPair G G)
  exact cons' ((fst G G).prod one) (cons' ((snd G G).prod one) (const ([] : Table)))

attribute [local irreducible] phase in
theorem attempt_poly : ComputableInPolyTime (fun p : Query × Nat => attempt p.1 p.2) A O := by
  let data := fst A G
  have right := (phase_poly true).comp data
  let parent := fst (encPair A G) G
  have pack := pair_poly.comp (parent.snd'.prod (snd (encPair A G) G))
  have together := optionMapWithInput (f := fun (p : (Query × Nat) × Equations) F => pair p.2 F)
    right pack
  have run := optionElimWithInput (body := fun (p : Query × Nat) F =>
    (phase p.1 p.2 true).map (pair F)) (phase_poly false) (const none) together
  exact run.of_enc_eq (fun p => by unfold attempt; cases phase p.1 p.2 false <;> rfl)

theorem findGuard_poly : ComputableInPolyTime findGuard Q (encOption N) := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact findWithInput (test := fun q v => (attempt q v).isSome) names (optionIsSome attempt_poly)

attribute [local irreducible] attempt findGuard in
theorem cover_poly : ComputableInPolyTime cover Q O := by
  have run := optionElimWithInput (body := attempt) findGuard_poly (const none) attempt_poly
  exact run.of_enc_eq (fun q => by unfold cover; cases findGuard q <;> rfl)

attribute [local irreducible] Support.recognize in
theorem compact_poly : ComputableInPolyTime compact T T := by
  have run := optionElimWithInput (body := fun (_ : Table) out => out) Support.recognize_poly id' (snd T T)
  exact run.of_enc_eq (fun ts => by unfold compact; cases Support.recognize ts <;> rfl)

theorem infer_poly : ComputableInPolyTime infer Q O :=
  optionMapWithInput (f := fun (_ : Query) => compact) cover_poly (compact_poly.comp (snd Q T))

attribute [local irreducible] infer total in
theorem decide_poly : ComputableInPolyTime decide Q Result := by
  have weight := total_poly.comp (snd Q T)
  have nz : ComputableInPolyTime (fun p : Query × Table => Decidable.decide (total p.2 ≠ 0))
      (encPair Q T) B := (bool_not.comp (intBin_isZero.comp weight)).of_enc_eq (by intro p; simp)
  exact optionMapWithInput (f := fun (_ : Query) ts => Decidable.decide (total ts ≠ 0)) infer_poly nz

def solve (q : Query) : Option Bool := (decide q).orElse fun _ => Implication.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decide q with
  | none => exact Implication.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have e : ans = b := by simpa [solve,h] using hit
    exact e ▸ decide_exact h

theorem solve_extends {q : Query} {b : Bool} (prior : Implication.solve q = some b) :
    solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using prior
  | some ans =>
    have eq : ans = b := Bool.eq_iff_iff.mpr ((decide_exact h).trans (Implication.solve_exact prior).symm)
    simp [solve,h,eq]

attribute [local irreducible] decide Implication.solve in
theorem solve_poly : ComputableInPolyTime solve Q Result := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) decide_poly
    Implication.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by unfold solve; cases decide q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Result :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
