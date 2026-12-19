import ResidualAffinePhaseMaskGramAlternationGuardedPairEnvelope

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)

set_option maxHeartbeats 1450000

private abbrev Q := encQuery
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev T := encTable
private abbrev I := encIntBin
private abbrev A := encPair Q N
private abbrev P := encPair Q (encPair N N)
private abbrev Two := encPair G G
private abbrev Result := encOption B

theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  RankOneClosure.close_poly.comp Implication.strengthen_poly

theorem relax_poly : ComputableInPolyTime relax Q Q :=
  prepare_poly.comp (MinimumClause.normalize_poly.comp prepare_poly)

attribute [local irreducible] relax slice in
theorem one_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => one p.1 p.2 b) A G := by
  let frame : ComputableInPolyTime (fun q : Query => q.1) Q G := fst G C
  exact frame.comp (relax_poly.comp (slice_poly b))

attribute [local irreducible] relax slice in
theorem cell_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Query × (Nat × Nat) => cell p.1 p.2.1 p.2.2 a b) P G := by
  let uv := snd Q (encPair N N)
  let frame : ComputableInPolyTime (fun q : Query => q.1) Q G := fst G C
  have first := (slice_poly a).comp ((fst Q (encPair N N)).prod uv.fst')
  have second := (slice_poly b).comp (first.prod uv.snd')
  exact frame.comp (relax_poly.comp second)

private theorem pair_poly :
    ComputableInPolyTime (fun p : Equations × Equations => pair p.1 p.2) Two T := by
  let one := const (1 : Int) (encOut := I) (encIn := Two)
  exact cons' ((fst G G).prod one) (cons' ((snd G G).prod one) (const ([] : Table)))

attribute [local irreducible] one Envelope.join pair in
theorem single_poly :
    ComputableInPolyTime (fun p : Query × Nat => single p.1 p.2) A G :=
  Envelope.join_poly.comp (pair_poly.comp ((one_poly false).prod (one_poly true)))

private theorem four_poly :
    ComputableInPolyTime (fun p : (Equations × Equations) × (Equations × Equations) =>
      four p.1.1 p.1.2 p.2.1 p.2.2) (encPair Two Two) T :=
  listAppend' (pair_poly.comp (fst Two Two)) (pair_poly.comp (snd Two Two))

attribute [local irreducible] cell Envelope.join four in
theorem atPair_poly :
    ComputableInPolyTime (fun p : Query × (Nat × Nat) => atPair p.1 p.2.1 p.2.2) P G := by
  let left := (cell_poly false false).prod (cell_poly false true)
  let right := (cell_poly true false).prod (cell_poly true true)
  exact Envelope.join_poly.comp (four_poly.comp (left.prod right))

theorem partners_poly :
    ComputableInPolyTime (fun p : Query × Nat => partners p.1 p.2) A Ns := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp ((fst Q N).snd')
  let state := fst A N
  have diff := bool_not.comp (beq (snd A N) state.snd')
  exact filterWithInput (test := fun (p : Query × Nat) v => v != p.2) names diff

attribute [local irreducible] atPair partners in
theorem forFirst_poly :
    ComputableInPolyTime (fun p : Query × Nat => forFirst p.1 p.2) A G := by
  let state := fst A N
  have framed : ComputableInPolyTime (fun p : (Query × Nat) × Nat => (p.1.1,(p.1.2,p.2)))
      (encPair A N) P := state.fst'.prod (state.snd'.prod (snd A N))
  exact flatMapWithInput (f := fun (p : Query × Nat) v => atPair p.1 p.2 v) partners_poly
    (atPair_poly.comp framed)

theorem harvest_poly : ComputableInPolyTime harvest Q G := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact flatMapWithInput (f := forFirst) names forFirst_poly

theorem boost_poly : ComputableInPolyTime boost Q Q :=
  (Envelope.compressFrame_poly.comp (listAppend' harvest_poly (fst G C))).prod (snd G C)

attribute [local irreducible] boost Envelope.decide in
theorem decide_poly : ComputableInPolyTime decide Q Result := by
  have live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  exact (live.ite Envelope.decide_poly (const (some false))).comp boost_poly

def solve (q : Query) : Option Bool := (decide q).orElse fun _ => Envelope.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decide q with
  | none => exact Envelope.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have eq : ans = b := by simpa [solve,h] using hit
    exact eq ▸ decide_exact h

theorem solve_extends {q : Query} {b : Bool} (prior : Envelope.solve q = some b) :
    solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using prior
  | some ans =>
    have eq : ans = b := Bool.eq_iff_iff.mpr ((decide_exact h).trans (Envelope.solve_exact prior).symm)
    simp [solve,h,eq]

attribute [local irreducible] decide Envelope.solve in
theorem solve_poly : ComputableInPolyTime solve Q Result := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) decide_poly
    Envelope.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by unfold solve; cases decide q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Result :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope
