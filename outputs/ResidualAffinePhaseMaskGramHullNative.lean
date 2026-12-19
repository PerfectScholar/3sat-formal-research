import ResidualAffinePhaseMaskGramHull
import ResidualAffinePhaseMaskGramSupportNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames Board)

set_option maxHeartbeats 1800000

private abbrev T := encTable
private abbrev G := encSystem
private abbrev K := encEqn
private abbrev N := encNat
private abbrev Ns := encNames
private abbrev B := encBool
private abbrev P := BatchBinary.encRow
private abbrev Z := encPair P K
private abbrev F := encPair (encPair T Ns) G
private abbrev I := encIntBin
private abbrev M := encPair Ns G

theorem residual_poly : ComputableInPolyTime residual (encPair K P) B := by
  let ctx := fst (encPair K P) N
  let v := snd (encPair K P) N
  have vars := encAffineEquation_vars_polyTime N (fst K P)
  have bits := mapToBitsWithInput (f := fun (p : Eqn × Pins) v => read p.2 v) vars
    (read_poly.comp (ctx.snd'.prod v))
  have rhs := encAffineEquation_rhs_polyTime N (fst K P)
  exact (bool_xor.comp ((XORSAT.computableInPolyTime_sum.comp bits).prod rhs)).of_enc_eq
    (fun p => by simp only [residual,GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear,
      Bool.add_eq_xor,Function.comp_apply])

theorem mix_poly : ComputableInPolyTime mix (encPair K K) K := by
  let x := fst K K
  let y := snd K K
  have vars := listAppend' (encAffineEquation_vars_polyTime N x) (encAffineEquation_vars_polyTime N y)
  have rhs := bool_xor.comp ((encAffineEquation_rhs_polyTime N x).prod (encAffineEquation_rhs_polyTime N y))
  exact (encAffineEquation_mk_polyTime N vars rhs).of_enc_eq
    (fun p => by simp only [mix,Bool.add_eq_xor,Function.comp_apply])

attribute [local irreducible] residual mix in
theorem patch_poly : ComputableInPolyTime patch (encPair Z K) K := by
  let data := fst Z K
  let e := snd Z K
  have err := residual_poly.comp (e.prod data.fst')
  exact err.ite (mix_poly.comp (e.prod data.snd')) e

attribute [local irreducible] patch AffineRows.normalize in
theorem adjoin_poly : ComputableInPolyTime adjoin (encPair M Z) G := by
  let raw := encPair M Z
  let data := fst raw K
  let r := snd raw K
  have other := bool_not.comp (decide_eq' r data.snd'.snd')
  have keep := filterWithInput (test := fun (p : Grow) e => decide (e ≠ p.2.2))
    (fst M Z).snd' (other.of_enc_eq (fun p => by simp))
  have patchAll := mapWithInput (f := fun (p : Grow) e => patch (p.2,e)) keep
    (patch_poly.comp (data.snd'.prod r))
  exact AffineRows.normalize_poly.comp ((fst M Z).fst'.prod patchAll)

attribute [local irreducible] escape witness in
theorem escapePoint_poly : ComputableInPolyTime escapePoint F (encOption Z) := by
  let frame := fst (encPair T Ns) G
  let first := frame.fst'
  have e := escape_poly.comp (first.prod (snd (encPair T Ns) G))
  let req := fst F K
  let eq := snd F K
  have denied := cons' (AffineWidthTwo.negate_poly.comp eq) (const ([] : Equations))
  have read := witness_poly.comp ((req.fst'.fst'.prod denied).prod req.fst'.snd')
  have result := optionMapWithInput (f := fun (p : Frame × Eqn) w => (w,p.2)) read
    ((snd (encPair F K) P).prod (fst (encPair F K) P).snd')
  have run := optionElimWithInput (body := fun (p : Frame) e =>
    (witness ((p.1.1,[AffineWidthTwo.negate e]),p.1.2)).map (fun w => (w,e))) e (const none) result
  exact run.of_enc_eq (fun p => by
    cases h : escape (p.1.1,p.2) <;> simp [escapePoint,Function.comp_apply,h,Option.elim])

attribute [local irreducible] escapePoint adjoin in
theorem extendHull_poly : ComputableInPolyTime extendHull F G := by
  let frame := fst F Z
  let choice := snd F Z
  have grow := adjoin_poly.comp ((frame.fst'.snd'.prod frame.snd').prod choice)
  exact optionElimWithInput (body := fun (p : Frame) w => adjoin ((p.1.2,p.2),w)) escapePoint_poly
    (snd (encPair T Ns) G) grow

theorem seed_poly : ComputableInPolyTime seed (encPair Ns P) G := by
  let c := fst (encPair Ns P) N
  let n := snd (encPair Ns P) N
  have read' := read_poly.comp (c.snd'.prod n)
  exact mapWithInput (f := fun (p : Names × Pins) v => AffineClauseLearning.pin (v,read p.2 v))
    (fst Ns P) (AffineClauseLearning.pin_poly.comp (n.prod read'))

attribute [local irreducible] names extendHull seed in
private theorem recover_poly :
    ComputableInPolyTime (fun p : Table × Pins => grow (p.1,names p.1) (seed (names p.1,p.2)))
      (encPair T P) G := by
  let source := encPair T P
  let par := encPair T Ns
  let ts := fst T P
  let ns := names_poly.comp ts
  have seed' := seed_poly.comp (ns.prod (snd T P))
  have callback := extendHull_poly.comp (fst (encPair par G) N)
  have count : PolyBounded (fun p : Table × Pins => (source p).length) (fun p => (names p.1).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using ((length_list N).comp ns).polyBounded_length
  have space := count.mul (((PolyBounded.const 4).mul ns.polyBounded_length).add (.const 5))
  let inv (p : Table × Pins) (_ : Names) (rows : Equations) :=
    Board (names p.1) rows ∧ rows.length ≤ (names p.1).length
  exact (foldlWith_spec (step := fun frame rows (_ : Nat) => extendHull (frame,rows))
    (ts.prod ns) ns seed' callback inv (fun p => ⟨seed_board _,(seed_length _).le⟩)
    (fun p _ rows _ _ h =>
      ⟨extendHull_board (p := ((p.1,names p.1),rows)) h.1,
        (extendHull_length (p := ((p.1,names p.1),rows)) (fun _ hx => hx) h.1).trans h.2⟩)
    space (fun _ _ _ _ h => (AffineRows.board_size h.1).trans (Nat.mul_le_mul_right _ h.2))).1

attribute [local irreducible] names witness grow seed in
theorem hull_poly : ComputableInPolyTime hull T (encOption G) := by
  have args := (id'.prod (const ([] : Equations) (encOut := G))).prod names_poly
  have point := witness_poly.comp args
  exact optionMapWithInput (f := fun ts w => grow (ts,names ts) (seed (names ts,w))) point recover_poly

attribute [local irreducible] hull energy anchorWeight replacement in
theorem recognize_poly : ComputableInPolyTime recognize T (encOption T) := by
  let arg := encPair T G
  let data := fst arg I
  let w := snd arg I
  have saved := (id' (encIn := arg)).prod (anchorWeight_poly.comp ((snd T G).prod (fst T G)))
  have term := data.snd'.prod (intBin_neg.comp w)
  have err := listAppend' data.fst' (cons' term (const ([] : Table)))
  have zero := intBin_isZero.comp (energy_poly.comp err)
  have replace := replacement_poly.comp (data.snd'.prod w)
  have attempt := (zero.ite ((optionSome T).comp replace) (const none)).comp saved
  have body : ComputableInPolyTime (fun p : Table × Equations =>
      if energy (errorTerms (p.2,p.1)) = 0 then some (replacement (p.2,anchorWeight (p.2,p.1))) else none)
      arg (encOption T) := attempt.of_enc_eq (fun p => by
    by_cases h : energy (errorTerms (p.2,p.1)) = 0 <;>
      simp [Function.comp_apply,errorTerms] at h ⊢ <;> simp [h])
  have test := optionElimWithInput (body := fun ts H =>
    if energy (errorTerms (H,ts)) = 0 then some (replacement (H,anchorWeight (H,ts))) else none)
    hull_poly (const (some ([] : Table))) body
  exact test.of_enc_eq (fun p => by unfold recognize; cases hull p <;> rfl)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
