import ResidualAffineCoverClosureSolve
import ResidualAffineCoverEnvelopeNative

namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (implies_poly)

set_option maxRecDepth 13200
set_option maxHeartbeats 6800000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev M := encPair G G
private abbrev P := encPair G Q
private abbrev B := encBool
private abbrev O := encOption B

theorem inspect_poly :
    ComputableInPolyTime (fun p : Equations × Equations => inspect p.1 p.2) M (encOption G) := by
  let possible := XORSAT.computableInPolyTime_solve.comp (listAppend' (snd G G) (fst G G))
  let affine := AffineCoverEnvelope.blockNeg_poly
  let offer_ := (listIsEmpty' encEqn).ite (const none) (optionSome G)
  exact possible.ite (offer_.comp affine) (const (some []))

theorem offer_poly :
    ComputableInPolyTime (fun p : Query × Equations => offer p.1 p.2) (encPair Q G) (encOption M) := by
  let d := snd Q G
  let base := (fst Q G).fst'
  let inspected := inspect_poly.comp (base.prod d)
  let arg := fst (encPair Q G) G
  exact optionMapWithInput (f := fun (p : Query × Equations) e => (p.2,e)) inspected
    (arg.snd'.prod (snd (encPair Q G) G))

theorem pick_poly : ComputableInPolyTime pick Q (encOption M) :=
  findSome_poly (offer := offer) (snd G D) offer_poly

theorem advance_poly : ComputableInPolyTime advance Q Q := by
  let q := fst Q M
  let found := snd Q M
  let add := listAppend' q.fst' found.snd'
  let pending := AffineCoverLeaf.strip_poly.comp (q.snd'.prod found.fst')
  exact optionElimWithInput (body := fun (q : Query) (p : Move) => (q.1 ++ p.2,AffineCoverLeaf.strip q.2 p.1))
    pick_poly id' (add.prod pending)

theorem available_poly : ComputableInPolyTime available Q G := by
  let rows := (flatten encEqn).comp (snd G D)
  let flipped := (map AffineWidthTwo.negate_poly).comp rows
  exact listAppend' (fst G D) (listAppend' (const AffineCoverLeaf.bottom) flipped)

private def capacity (q : Query) : Nat :=
  2 * ((Q q).length * (2 * (G (available q)).length + 1)) + 1 + (Q q).length

theorem rounds_bits (q : Query) (i : Nat) (hi : i ≤ q.2.length) :
    (Q (advance^[i] q)).length ≤ capacity q := by
  let st := (advance^[i]) q
  have inv := round_invariants q i
  have pendingSize := length_encList_sublist G inv.2.1
  have pendingLe : (D st.2).length ≤ (Q q).length :=
    pendingSize.trans (length_le_encPair_right G D q)
  have baseLength := length_le_length_encList encEqn q.1
  have otherLength := length_le_length_encList G q.2
  have both : q.1.length + q.2.length ≤ (Q q).length := by
    rw [show (Q q).length = 2 * (G q.1).length + 1 + (D q.2).length from length_encPair q]
    change q.1.length ≤ (G q.1).length at baseLength
    change q.2.length ≤ (D q.2).length at otherLength
    omega
  have rowBound : st.1.length ≤ (Q q).length :=
    inv.2.2.1.trans ((Nat.add_le_add_left hi _).trans both)
  have boardSize : (G st.1).length ≤ (Q q).length * (2 * (G (available q)).length + 1) := by
    have each : ∀ e ∈ st.1,(encEqn e).length ≤ (G (available q)).length :=
      fun e he => length_le_encList_of_mem encEqn (inv.2.2.2 he)
    exact (length_encList_le encEqn st.1 each).trans (Nat.mul_le_mul_right _ rowBound)
  have expanded : (Q st).length = 2 * (G st.1).length + 1 + (D st.2).length := length_encPair st
  change (Q st).length ≤ capacity q
  rw [expanded]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 boardSize) 1) pendingLe

theorem close_poly : ComputableInPolyTime close Q Q := by
  let input : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
  let avail := available_poly.polyBounded_length
  have h : PolyBounded (fun q : Query => (Q q).length) capacity :=
    ((PolyBounded.const 2).mul (input.mul (((PolyBounded.const 2).mul avail).add (.const 1)))).add
      (.const 1) |>.add input
  exact iterate ((length_list G).comp (snd G D)) id' advance_poly h rounds_bits

theorem prepare_poly : ComputableInPolyTime prepare Q P := by
  let initialized := (snd Q G).prod (fst Q G).snd'
  let result := (snd Q G).prod (close_poly.comp initialized)
  exact result.comp (id'.prod AffineCoverEnvelope.envelope_poly)

theorem compress_poly : ComputableInPolyTime compress Q (encOption M) := by
  let empty := (listIsEmpty' G).comp (snd G Q).snd'
  let band := (fst G Q).prod (snd G Q).fst'
  let choose := empty.ite ((optionSome M).comp band) (const none)
  exact choose.comp prepare_poly

theorem test_poly : ComputableInPolyTime test (encPair G P) O := by
  let prep := snd G P
  let stay := implies_poly.comp ((fst G P).prod prep.fst')
  exact stay.ite (AffineCoverLeaf.run_poly.comp prep.snd') (const (some true))

theorem run_poly : ComputableInPolyTime run Q O :=
  test_poly.comp ((fst G D).prod prepare_poly)

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O := by
  let compiled := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_poly
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (run_poly.comp ((const []).prod compiled)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverClosure

