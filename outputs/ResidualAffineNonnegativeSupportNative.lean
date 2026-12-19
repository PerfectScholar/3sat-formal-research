import ResidualAffineNonnegativeSupport

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Nonnegative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames Board)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev T := encTable
private abbrev G := encSystem
private abbrev K := encEqn
private abbrev N := encNat
private abbrev Ns := encNames
private abbrev B := encBool
private abbrev P := BatchBinary.encRow
private abbrev Q := encPair T G
private abbrev D := encPair Q Ns
private abbrev Z := encPair P K
private abbrev F := encPair (encPair T Ns) G
private abbrev M := encPair Ns G

theorem occurs_poly : ComputableInPolyTime occurs Q B :=
  (bool_not.comp (intBin_isZero.comp (total_poly.comp masked_poly))).of_enc_eq (fun p => by simp [occurs])

attribute [local irreducible] occurs pins in
theorem choose_poly : ComputableInPolyTime (fun p : ((Table × AffineRows.Equations) × Pins) × Nat =>
    choose p.1.1 p.1.2 p.2) (encPair (encPair Q P) N) P := by
  let ctx := fst (encPair Q P) N
  let v := snd (encPair Q P) N
  let no := cons' (v.prod (const (encOut := B) false)) ctx.snd'
  let yes := cons' (v.prod (const (encOut := B) true)) ctx.snd'
  have region := listAppend' (pins_poly.comp no) ctx.fst'.snd'
  have has := occurs_poly.comp (ctx.fst'.fst'.prod region)
  exact has.ite no yes

private theorem choose_growth (p : Table × AffineRows.Equations) (ps : Pins) (v : Nat) :
    (P (choose p ps v)).length ≤ (P ps).length + (4*(N v).length + 5) := by
  unfold choose
  dsimp only
  split <;> change (encList (encPair N B) ((v,_)::ps)).length ≤ _
  all_goals
    rw [encList_cons,List.length_append,length_frame,length_encPair]
    simp only [B,encBool_apply,List.length_cons,List.length_nil]
    rw [show (encList (encPair N B) ps).length = (P ps).length from rfl]
    omega

attribute [local irreducible] occurs choose in
theorem witness_poly : ComputableInPolyTime witness D (encOption P) := by
  let todo := snd Q Ns
  let ctx := fst (encPair D P) N
  have advance := choose_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair D P) N))
  have loop : ComputableInPolyTime (fun p : Search => p.2.foldl (choose p.1) []) D P := by
    refine foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := P)
      (list := Prod.snd) (step := fun p : Search => choose p.1)
      (growth := fun p => 4*(D p).length + 5) (const ([] : Pins))
      ⟨todo,advance,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 5),?_⟩
    intro p ps v used
    have width : (N v).length ≤ (D p).length :=
      (length_le_encList_of_mem N used).trans (length_le_encPair_right Q Ns p)
    exact (choose_growth p.1 ps v).trans (by omega)
  exact (occurs_poly.comp (fst Q Ns)).ite ((optionSome P).comp loop) (const none)

attribute [local irreducible] occurs in
theorem escape_poly : ComputableInPolyTime escape Q (encOption K) := by
  let ctx := fst Q K
  let e := snd Q K
  have cut := (AffineWidthTwo.negate_poly.comp e)
  have one := cons' cut (const ([] : AffineRows.Equations))
  exact findWithInput (test := fun (p : Table × AffineRows.Equations) e => occurs (p.1,[AffineWidthTwo.negate e]))
    (snd T G) (occurs_poly.comp (ctx.fst'.prod one))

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
      ⟨(extend_board_length (p := ((p.1,names p.1),rows)) h.1).1,
        (extend_board_length (p := ((p.1,names p.1),rows)) h.1).2.trans h.2⟩)
    space (fun _ _ _ _ h => (AffineRows.board_size h.1).trans (Nat.mul_le_mul_right _ h.2))).1

attribute [local irreducible] names witness grow seed in
theorem hull_poly : ComputableInPolyTime hull T (encOption G) := by
  have args := (id'.prod (const ([] : Equations) (encOut := G))).prod names_poly
  have point := witness_poly.comp args
  exact optionMapWithInput (f := fun ts w => grow (ts,names ts) (seed (names ts,w))) point recover_poly

#print axioms occurs_poly
#print axioms choose_poly
#print axioms witness_poly
#print axioms escape_poly
#print axioms escapePoint_poly
#print axioms extendHull_poly
#print axioms hull_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Nonnegative
