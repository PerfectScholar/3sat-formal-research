import ResidualHornSharedAffineSolve
import ResidualHornSharedBinaryNative
import ResidualAffinePhaseMaskGramHullNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedClosure (Blocks Job encBlocks)
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins adjoin adjoin_poly seed_poly seed_board seed_length read_poly pins_poly)

set_option maxHeartbeats 2350000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev I := encPair Q K
private abbrev F := encPair I G
private abbrev V := encBlocks
private abbrev J := encPair V K
private abbrev R := BatchBinary.encRow
private abbrev O := encOption B

private theorem choose_poly {X : Type} (encX : X ↪ List Bool) {test : X → Pins → Bool}
    (query : ComputableInPolyTime (fun p : X × Pins => test p.1 p.2) (encPair encX R) B) :
    ComputableInPolyTime (fun p : (X × Pins) × Nat => choose (test p.1.1) p.1.2 p.2)
      (encPair (encPair encX R) N) R := by
  let env := fst (encPair encX R) N
  let v := snd (encPair encX R) N
  let no := cons' (v.prod (const (encOut := B) false)) env.snd'
  let fact := bool_not.comp (query.comp (env.fst'.prod no))
  exact cons' (v.prod fact) env.snd'

private theorem choose_growth (test : Pins → Bool) (ps : Pins) (v : Nat) :
    (R (choose test ps v)).length ≤ (R ps).length + (4*(N v).length + 5) := by
  unfold choose
  change (encList (encPair N B) ((v,_)::ps)).length ≤ _
  rw [encList_cons,List.length_append,length_frame,length_encPair]
  simp only [B,encBool_apply,List.length_cons,List.length_nil]
  rw [show (encList (encPair N B) ps).length = (R ps).length from rfl]
  omega

theorem recover_poly {X : Type} (encX : X ↪ List Bool) {test : X → Pins → Bool}
    (query : ComputableInPolyTime (fun p : X × Pins => test p.1 p.2) (encPair encX R) B) :
    ComputableInPolyTime (fun p : X × Names => recover (test p.1) p.2) (encPair encX K) R := by
  let input := encPair encX K
  let ctx := fst (encPair input R) N
  let step := (choose_poly encX query).comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair input R) N))
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := K) (encB := R)
    (list := Prod.snd) (step := fun p : X × Names => choose (test p.1))
    (growth := fun p => 4*(input p).length + 5) (const ([] : Pins))
    ⟨snd encX K,step,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 5),?_⟩
  intro p ps v used
  have width : (N v).length ≤ (input p).length :=
    (length_le_encList_of_mem N used).trans (length_le_encPair_right encX K p)
  exact (choose_growth (test p.1) ps v).trans (by omega)

private theorem withViolation_poly :
    ComputableInPolyTime (fun p : Mixed × Eqn => withViolation p.1 p.2) (encPair Q E) Q := by
  let b := fst Q E
  let e := AffineWidthTwo.negate_poly.comp (snd Q E)
  exact (cons' e b.fst').prod b.snd'

private theorem escape_poly (cap : Nat) : ComputableInPolyTime (escape cap) F (encOption E) := by
  let env := fst F E
  let query := withViolation_poly.comp (env.fst'.fst'.prod (snd F E))
  let flag := (SharedClosure.ask_poly (cap+1)).comp (query.prod (const (encOut := R) []))
  exact findWithInput (test := fun (p : Frame) e => SharedClosure.ask (cap+1) (withViolation p.1.1 e) [])
    (snd I G) flag

private theorem point_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Request × Eqn => point cap p.1 p.2) (encPair I E) R := by
  let req := fst I E
  let query := withViolation_poly.comp (req.fst'.prod (snd I E))
  exact (recover_poly Q (SharedClosure.ask_poly (cap+1))).comp (query.prod req.snd')

private theorem advance_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Frame => advance cap p.1 p.2) F G := by
  let env := fst F E
  let e := snd F E
  let newPoint := (point_poly cap).comp (env.fst'.prod e)
  let patch := adjoin_poly.comp ((env.fst'.snd'.prod env.snd').prod (newPoint.prod e))
  exact (optionElimWithInput (body := fun (p : Frame) e =>
    adjoin ((p.1.2,p.2),(point cap p.1 e,e))) (escape_poly cap) (snd I G) patch).of_enc_eq
    (fun p => by cases h : escape cap p <;> simp [advance,Option.elim,h])

private theorem grow_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Request × Pins => grow cap p.1 p.2) (encPair I R) G := by
  let scope := (fst I R).snd'
  let init := seed_poly.comp (scope.prod (snd I R))
  let count := (length_list N).comp scope
  have num : PolyBounded (fun p : Request × Pins => (encPair I R p).length) (fun p => p.1.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using count.polyBounded_length
  have size := num.mul (((PolyBounded.const 4).mul scope.polyBounded_length).add (.const 5))
  apply iterateWith (par := Prod.fst) (step := advance cap) (fst I R) count init (advance_poly cap) size
  intro p k _
  have bounded := iterate_bounds cap p.1 k _ (seed_board (p.1.2,p.2))
  exact (AffineRows.board_size bounded.1).trans
    (Nat.mul_le_mul_right _ (by simpa only [seed_length] using bounded.2))

theorem hull_poly (cap : Nat) : ComputableInPolyTime (hull cap) I G := by
  let w := recover_poly Q (SharedClosure.ask_poly cap)
  let live := (SharedClosure.ask_poly cap).comp ((fst Q K).prod (const (encOut := R) []))
  exact live.ite ((grow_poly cap).comp ((id' (encIn := I)).prod w)) (const impossible)

theorem frame_poly (cap : Nat) : ComputableInPolyTime (frame cap) J G := by
  let collect := (hull_poly cap).comp ((snd J Q).prod (fst J Q).snd')
  exact flatMapWithInput (f := fun (p : Job) b => hull cap (b,p.2)) (fst V K) collect

theorem askAffine_poly :
    ComputableInPolyTime (fun p : Equations × Pins => askAffine p.1 p.2) (encPair G R) B :=
  XORSAT.computableInPolyTime_solve.comp (listAppend' (pins_poly.comp (snd G R)) (fst G R))

private theorem assignment_poly : ComputableInPolyTime
    (fun p : (Names × Equations) × Nat => assignment p.1 p.2) (encPair (encPair K G) N) B := by
  let data := encPair K G
  let witness := (recover_poly G askAffine_poly).comp ((snd K G).prod (fst K G))
  exact read_poly.comp ((witness.comp (fst data N)).prod (snd data N))

private theorem reads_poly : ComputableInPolyTime
    (fun p : Names × Equations => SharedBinary.reads p.1 (assignment p)) (encPair K G) R := by
  let data := encPair K G
  exact mapWithInput (f := fun (p : Names × Equations) v => (v,assignment p v)) (fst K G)
    ((snd data N).prod assignment_poly)

private theorem decideWith_poly (cap : Nat) :
    ComputableInPolyTime (decideWith cap) (encPair J G) O := by
  let board := fst J G
  let eqs := snd J G
  let reads := reads_poly.comp (board.snd'.prod eqs)
  let replay := (SharedClosure.each_poly cap).comp (board.fst'.prod reads)
  exact (XORSAT.computableInPolyTime_solve.comp eqs).ite
    (replay.ite (const (some true)) (const none)) (const (some false))

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) V O := by
  let input := (id' (encIn := V)).prod SharedClosure.shared_poly
  let prepared := (id' (encIn := J)).prod (frame_poly cap)
  let allowed := allWithInput (test := fun (_ : Blocks) b => SharedClosure.eligible cap b) (id' (encIn := V))
    ((SharedClosure.eligible_poly cap).comp (snd V Q))
  exact (allowed.ite ((decideWith_poly cap).comp (prepared.comp input)) (const none)).of_enc_eq
    (fun bs => by simp [solve])

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) V O := by
  let first := SharedBinary.run_poly cap
  exact ((optionIsSome first).ite first (solve_poly cap)).of_enc_eq (fun bs => by
    cases h : SharedBinary.run cap bs <;> simp [run,h])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine
