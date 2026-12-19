import ResidualAffineDenialOrbitAffineComplementPartialSweep
import ResidualAffineDenialOrbitAffineComplementFeedbackNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn encNames)
open CollectiveCover (Fiber)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxRecDepth 23000
set_option maxHeartbeats 5400000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev K := encNames
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Bit := encBits
private abbrev Words := encList Bit
private abbrev F := encPair (encPair G G) Bit
private abbrev T := encPair G Words
private abbrev Ts := encList T
private abbrev I := encPair F Ts
private abbrev W := encPair G Ts
private abbrev S := encPair B W
private abbrev O := encOption B

private theorem parity_poly :
    ComputableInPolyTime (fun p : Word × Word => parity p.1 p.2) (encPair Bit Bit) B :=
  XORSAT.computableInPolyTime_sum.comp (bitsZipWith Bool.and)

private theorem count_poly :
    ComputableInPolyTime (fun p : (List Word × Word) × Bool => count p.1.1 p.1.2 p.2)
      (encPair (encPair Words Bit) B) N := by
  let P := encPair (encPair Words Bit) B
  let q := fst P Bit
  let w := snd P Bit
  let side := parity_poly.comp (w.prod q.fst'.snd')
  let kept := filterWithInput (test := fun (p : (List Word × Word) × Bool) w => parity w p.1.2 == p.2)
    (fst (encPair Words Bit) B).fst' (beq side q.snd')
  exact unary_to_binary.comp ((length_list Bit).comp kept)

private theorem liftVars_poly :
    ComputableInPolyTime (fun p : Equations × Word => liftVars p.1 p.2) (encPair G Bit) K := by
  let P := encPair G Bit
  let Item := encPair E B
  let flags := bitsToList.comp (snd G Bit)
  let pairs := (ComputableInPolyTime.zip E B).comp ((fst G Bit).prod flags)
  let keep := filterWithInput (test := fun (_ : Equations × Word) x => x.2) pairs (snd P Item).snd'
  let vars := (encAffineEquation_vars_polyTime N id').comp (fst E B)
  exact (flatten N).comp ((map vars).comp keep)

attribute [local irreducible] liftVars in
private theorem row_poly :
    ComputableInPolyTime (fun p : (Equations × Word) × Bool => row p.1.1 p.1.2 p.2)
      (encPair (encPair G Bit) B) E :=
  encAffineEquation_mk_polyTime N
    (liftVars_poly.comp (fst (encPair G Bit) B)) (snd (encPair G Bit) B)

private theorem width_poly : ComputableInPolyTime width T U := by
  let n := (length_list E).comp (fst G Words)
  let stored := unary_to_binary.comp ((length_list Bit).comp (snd G Words))
  let fits := binary_le' (binary_two_pow.comp n) (binary_mul' (const 2) stored)
  exact (fits.ite n (const 0)).of_enc_eq (fun _ => by
    simp only [width,Function.comp_apply,decide_eq_true_eq])

theorem masks_poly : ComputableInPolyTime masks T Words := by
  apply bitsEnumList_of_polyBounded width_poly
  apply PolyBounded.of_forall_le 2 1
  intro t
  have stored : t.2.length ≤ (T t).length := (length_le_length_encList Bit _).trans
    (length_le_encPair_right G Words t)
  rw [Nat.pow_one]
  unfold width
  split <;> omega

attribute [local irreducible] count row in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Table × Word => offer p.1 p.2) (encPair T Bit) (encOption E) := by
  let P := encPair T Bit
  let chart := (fst T Bit).fst'
  let occ := (fst T Bit).snd'
  let mask := snd T Bit
  let nonzero := contains (bitsToList.comp mask) (const true)
  let half := binary_two_pow.comp (unary_sub' ((length_list E).comp chart) (const 1))
  let data := occ.prod mask
  let full (b : Bool) := beq (count_poly.comp (data.prod (const (encOut := B) b))) half
  let emit (b : Bool) := (optionSome E).comp (row_poly.comp ((chart.prod mask).prod (const (encOut := B) b)))
  exact nonzero.ite ((full false).ite (emit true) ((full true).ite (emit false) (const none))) (const none)

attribute [local irreducible] masks offer in
theorem constraints_poly : ComputableInPolyTime constraints T G := by
  let notes := mapWithInput (f := offer) masks_poly offer_poly
  let result := (present_poly E).comp notes
  exact result.of_enc_eq (fun _ => by
    simp only [constraints,Function.comp_apply,List.filterMap_map]
    rfl)

attribute [local irreducible] constraints AffineComplement.prepare in
theorem necessary_poly : ComputableInPolyTime necessary (encPair F T) G :=
  constraints_poly.comp CollectiveCover.affinePrepare_poly

attribute [local irreducible] necessary Feedback.bare Feedback.canonical in
private theorem fromTable_poly :
    ComputableInPolyTime (fun p : List Nat × Equations × Table => fromTable p.1 p.2.1 p.2.2)
      (encPair K (encPair G T)) (encOption E) := by
  let P := encPair K (encPair G T)
  let data := snd K (encPair G T)
  let necessary := necessary_poly.comp ((Feedback.bare_poly.comp data.fst').prod data.snd')
  let rows := Feedback.canonical_poly.comp ((fst K (encPair G T)).prod necessary)
  let s := (fst P E).snd'.fst'
  let e := snd P E
  let check := bool_not.comp (AffineWidthTwo.implies_poly.comp (s.prod e))
  exact findWithInput (test := fun (p : List Nat × Equations × Table) e =>
    !AffineWidthTwo.implies (p.2.1,e)) rows check

attribute [local irreducible] fromTable in
private theorem firstNew_poly :
    ComputableInPolyTime (fun p : List Nat × Feedback.Board => firstNew p.1 p.2) (encPair K W) (encOption E) := by
  let ctx := fst (encPair K W) T
  let t := snd (encPair K W) T
  exact findSome_poly (offer := fun (p : List Nat × Feedback.Board) t => fromTable p.1 p.2.1 t)
    (snd K W).snd' (fromTable_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod t)))

attribute [local irreducible] Feedback.advance firstNew in
private theorem step_poly :
    ComputableInPolyTime (fun p : List Nat × Feedback.Board => step p.1 p.2) (encPair K W) (encOption W) := by
  let P := encPair K W
  let s := snd K W
  let solved := XORSAT.computableInPolyTime_solve.comp s.fst'
  let withRow := (cons' (snd P E) (fst P E).snd'.fst').prod (fst P E).snd'.snd'
  let propose := optionMapWithInput (f := fun (p : List Nat × Feedback.Board) e => (e :: p.2.1,p.2.2)) firstNew_poly withRow
  let origin := fst P W
  let next := snd P W
  let count := (length_list T).comp (snd G Ts)
  let shorter := unary_lt' (count.comp next) (count.comp origin.snd')
  let check := shorter.ite ((optionSome W).comp next) (propose.comp origin)
  let go := check.comp ((id' (encIn := P)).prod Feedback.advance_poly)
  exact (solved.ite go (const none)).of_enc_eq (fun _ => by
    simp only [step,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] step in
private theorem tick_poly :
    ComputableInPolyTime (fun p : List Nat × Feedback.State => tick p.1 p.2) (encPair K S) S := by
  let P := encPair K S
  let s := snd K S
  let plan := step_poly.comp ((fst K S).prod s.snd')
  let out := optionElimWithInput (body := fun (_ : List Nat × Feedback.State) q => (false,q)) plan
    ((const (encOut := B) true).prod s.snd') ((const (encOut := B) false).prod (snd P W))
  exact s.fst'.ite s out

private theorem rounds_poly : ComputableInPolyTime rounds I U :=
  unary_add' (unary_add' ((length_list T).comp (snd F Ts))
    ((length_list N).comp Feedback.names_poly)) (const 2)

private theorem capacity_poly : ComputableInPolyTime capacity I U :=
  unary_add' (unary_add' Feedback.capacity_poly ((length_list N).comp Feedback.names_poly)) (const 1)

private def stateSize (p : Feedback.Input) : Nat :=
  4 + 2 * (capacity p * (4 * (K (Feedback.names p)).length + 5)) + (Ts p.2).length

private theorem size_bound {p : Feedback.Input} {s : Feedback.State} (ok : Invariant p s) :
    (S s).length ≤ stateSize p := by
  have rows : s.2.1.length ≤ capacity p := by have h := ok.2.1; omega
  exact Feedback.tapeSize_bound ok.1 rows ok.2.2

private theorem size_polyBounded : PolyBounded (fun (p : Feedback.Input) => (I p).length) stateSize := by
  have cap : PolyBounded (fun (p : Feedback.Input) => (I p).length) capacity := by
    simpa only [encUnary_apply,List.length_replicate] using capacity_poly.polyBounded_length
  have row := ((PolyBounded.const 4).mul Feedback.names_poly.polyBounded_length).add (.const 5)
  exact (((PolyBounded.const 4).add ((PolyBounded.const 2).mul (cap.mul row))).add
    (snd F Ts).polyBounded_length)

attribute [local irreducible] Feedback.names Feedback.start tick in
theorem close_poly : ComputableInPolyTime close I S :=
  (iterateWith_spec Feedback.names_poly rounds_poly Feedback.start_poly tick_poly
    (fun p _ s => Invariant p s) start_inv (fun _ _ _ _ inv => tick_inv inv)
    size_polyBounded (fun _ _ _ _ inv => size_bound inv)).1

attribute [local irreducible] close Feedback.verdict in
theorem run_poly : ComputableInPolyTime run I O := Feedback.verdict_poly.comp close_poly.snd'

attribute [local irreducible] run in
theorem refutes_poly : ComputableInPolyTime refutes I B :=
  beq run_poly (const (some false))

#print axioms masks_poly
#print axioms necessary_poly
#print axioms close_poly
#print axioms run_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial
