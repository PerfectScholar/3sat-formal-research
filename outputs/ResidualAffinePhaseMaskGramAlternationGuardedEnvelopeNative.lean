import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeBound

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encNames encSystem)

set_option maxHeartbeats 1700000

private abbrev Q := encQuery
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev K := encNames
private abbrev B := encBool
private abbrev T := encTable
private abbrev I := encIntBin
private abbrev A := encPair Q N
private abbrev Result := encOption B

theorem join_poly : ComputableInPolyTime join T G := by
  have run := optionElimWithInput (body := fun (_ : Table) (F : Equations) => F)
    Support.hull_poly (const impossible) (snd T G)
  exact run.of_enc_eq (fun ts => by unfold join; cases Support.hull ts <;> rfl)

private theorem table_poly : ComputableInPolyTime (fun p : Equations × Equations => pair p.1 p.2)
    (encPair G G) T := by
  let one := const (1 : Int) (encOut := I) (encIn := encPair G G)
  exact cons' ((fst G G).prod one) (cons' ((snd G G).prod one) (const ([] : Table)))

attribute [local irreducible] normalizeSlice pair join in
theorem atGuard_poly : ComputableInPolyTime (fun p : Query × Nat => atGuard p.1 p.2) A G := by
  let board : ComputableInPolyTime (fun q : Query => q.1) Q G := fst G C
  have frames : ComputableInPolyTime (fun p : Query × Nat =>
      ((normalizeSlice p.1 p.2 false).1,(normalizeSlice p.1 p.2 true).1)) A (encPair G G) :=
    (board.comp (normalizeSlice_poly false)).prod (board.comp (normalizeSlice_poly true))
  exact join_poly.comp (table_poly.comp frames)

theorem compressFrame_poly : ComputableInPolyTime compressFrame G G := by
  let seed := cons' ((id' (encIn := G)).prod (const (1 : Int) (encOut := I))) (const ([] : Table))
  exact join_poly.comp seed

theorem harvest_poly : ComputableInPolyTime harvest Q G := by
  let vars := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact flatMapWithInput (f := atGuard) vars atGuard_poly

theorem nextFrame_poly : ComputableInPolyTime nextFrame Q G :=
  compressFrame_poly.comp (listAppend' harvest_poly (fst G C))

attribute [local irreducible] nextFrame same in
theorem sweep_poly : ComputableInPolyTime sweep Q Q := by
  let old := fst Q G
  let new := snd Q G
  have equal := same_poly.comp (new.prod old.fst')
  have run := (equal.ite old (new.prod old.snd')).comp (id'.prod nextFrame_poly)
  exact run

theorem alphabet_poly : ComputableInPolyTime alphabet Q K :=
  listAppend' (AffineRows.labels_poly.comp (fst G C))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))

theorem refineFrame_poly : ComputableInPolyTime refineFrame Q Q := by
  let steps := unary_add' ((length_list N).comp alphabet_poly) (const 1)
  have bound : PolyBounded (fun q : Query => (Q q).length)
      (fun q => 2 * ((G q.1).length + boardBudget (alphabet q)) + 1 + (C q.2).length) := by
    have env := (envelopeBits_poly.comp alphabet_poly).polyBounded
    have extra : PolyBounded (fun q : Query => (Q q).length)
        (fun q => boardBudget (alphabet q)) := env.add (.const (G impossible).length)
    exact ((((PolyBounded.const 2).mul ((fst G C).polyBounded_length.add extra)).add
      (.const 1)).add (snd G C).polyBounded_length)
  refine iterateWith (par := id) (step := fun (_ : Query) => sweep) id' steps id'
    (sweep_poly.comp (snd Q Q)) bound ?_
  intro q i _
  let current := sweep^[i] q
  have h : (G current.1).length ≤ (G q.1).length + boardBudget (alphabet q) :=
    (iterate_bounded q i).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have body : current.2 = q.2 := iterate_body q i
  change (Q current).length ≤ _
  change (encPair G C current).length ≤ _
  rw [length_encPair,body]
  omega

def decide (q : Query) : Option Bool := Closure.decide (refineFrame q)

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (Closure.decide_exact hit).trans (exists_congr (refine_exact q))

theorem decide_poly : ComputableInPolyTime decide Q Result :=
  Closure.decide_poly.comp refineFrame_poly

def solve (q : Query) : Option Bool := (decide q).orElse fun _ => Guarded.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decide q with
  | none => exact Guarded.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have e : ans = b := by simpa [solve,h] using hit
    exact e ▸ decide_exact h

theorem solve_extends {q : Query} {b : Bool} (prior : Guarded.solve q = some b) :
    solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using prior
  | some ans =>
    have sameAnswer : ans = b :=
      Bool.eq_iff_iff.mpr ((decide_exact h).trans (Guarded.solve_exact prior).symm)
    simp [solve,h,sameAnswer]

attribute [local irreducible] decide Guarded.solve in
theorem solve_poly : ComputableInPolyTime solve Q Result := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) decide_poly
    Guarded.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by unfold solve; cases decide q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Result :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope
