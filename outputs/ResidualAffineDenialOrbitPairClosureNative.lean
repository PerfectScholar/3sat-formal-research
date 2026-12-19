import ResidualAffineDenialOrbitPairClosure
import ResidualAffineDenialOrbitPairHullNative
import ResidualAffineDenialOrbitPairEscapeNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn encNames)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5100000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := encNames
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev B := encBool
private abbrev U := encUnary
private abbrev T := encPair G (encList encBits)
private abbrev Ts := encList T
private abbrev P := encPair K Ts
private abbrev X := encPair P G
private abbrev Y := encPair X T
private abbrev Z := encPair Y T
private abbrev S := encPair B G
private abbrev F := encPair (encPair G G) encBits
private abbrev I := encPair F Ts
private abbrev O := encOption B

private abbrev Banks := encPair T T
private abbrev PairInput := encPair G Banks

theorem skips_poly : ComputableInPolyTime skips PairInput B := by
  let base := fst G Banks
  let charts := snd G Banks
  let left := charts.fst'
  let right := charts.snd'
  let cap := unary_add' ((length_list E).comp left.fst') ((length_list E).comp right.fst')
  let one := cons' left (const [])
  let both := cons' left (cons' right (const []))
  let density := SparseHull.light_poly.comp (cap.prod (base.prod ((beq left right).ite one both)))
  exact PairEscape.certifies_poly.ite (const true) density

theorem offer_poly : ComputableInPolyTime (fun p : ((Program × AffineRows.Equations) × Table) × Table =>
    offer p.1.1.1.1 p.1.1.2 p.1.2 p.2) Z (encOption E) := by
  let env := fst Y T
  let chartPair := env.snd'.prod (snd Y T)
  let fromBase := env.fst'.snd'
  let names := env.fst'.fst'.fst'
  let pair := fromBase.prod chartPair
  let skip := skips_poly.comp pair
  let hull := PairHull.sparseHull_poly.comp (pair.prod names)
  let base := fst Z E
  let e := snd Z E
  let fresh := bool_not.comp (AffineWidthTwo.implies_poly.comp (base.fst'.fst'.snd'.prod e))
  let scan := findWithInput
    (test := fun (p : ((Program × AffineRows.Equations) × Table) × Table) e =>
      !AffineWidthTwo.implies (p.1.1.2,e)) hull fresh
  exact skip.ite (const none) scan

theorem firstFresh_poly :
    ComputableInPolyTime (fun p : Program × AffineRows.Equations => firstFresh p.1 p.2) X (encOption E) := by
  let inner := findSome_poly
    (offer := fun (p : (Program × AffineRows.Equations) × Table) r => offer p.1.1.1 p.1.2 p.2 r)
    (fst X T).fst'.snd' offer_poly
  exact findSome_poly
    (offer := fun (p : Program × AffineRows.Equations) l => p.1.2.findSome? (offer p.1.1 p.2 l))
    (fst P G).snd' inner

theorem tick_poly :
    ComputableInPolyTime (fun p : Program × State => tick p.1 p.2) (encPair P S) S := by
  let board := snd P S
  let find := firstFresh_poly.comp ((fst P S).prod board.snd')
  let row := snd (encPair P S) E
  let input := fst (encPair P S) E
  let save := (const (encOut := B) false).prod (cons' row input.snd'.snd')
  let stop := (const (encOut := B) true).prod board.snd'
  exact board.fst'.ite board
    (optionElimWithInput (body := fun (p : Program × State) e => (false,e::p.2.2)) find stop save)

private theorem program_poly : ComputableInPolyTime program I P := Feedback.names_poly.prod (snd F Ts)

private theorem start_poly : ComputableInPolyTime start I S :=
  Feedback.start_poly.fst'.prod Feedback.start_poly.snd'.fst'

private theorem fuel_poly : ComputableInPolyTime fuel I U :=
  unary_add' ((length_list encNat).comp program_poly.fst') (const 2)

private theorem capacity_poly : ComputableInPolyTime capacity I U := by
  let base := CollectiveCover.conditioned_poly.comp (fst F Ts)
  let rows := (length_list E).comp base
  let names := (length_list encNat).comp program_poly.fst'
  exact unary_add' (unary_add' rows names) (const 1)

private def stateSize (p : Feedback.Input) : Nat :=
  3 + capacity p * (4 * (K (program p).1).length + 5)

private theorem size_bound {p : Feedback.Input} {s : State} (inv : Invariant p s) :
    (S s).length ≤ stateSize p := by
  have len : s.2.length ≤ capacity p := Nat.le_trans (Nat.le_add_right ..) inv.2
  have rows := (AffineRows.board_size inv.1).trans (Nat.mul_le_mul_right _ len)
  rw [length_encPair,encBool_apply,List.length_singleton]
  exact Nat.add_le_add_left rows 3

private theorem size_polyBounded : PolyBounded (fun (p : Feedback.Input) => (I p).length) stateSize := by
  have count : PolyBounded (fun (p : Feedback.Input) => (I p).length) capacity := by
    simpa only [encUnary_apply,List.length_replicate] using capacity_poly.polyBounded_length
  exact (PolyBounded.const 3).add (count.mul (((PolyBounded.const 4).mul
    program_poly.fst'.polyBounded_length).add (.const 5)))

attribute [local irreducible] program fuel start tick in
theorem close_poly : ComputableInPolyTime close I S :=
  (iterateWith_spec program_poly fuel_poly start_poly tick_poly
    (fun p _ s => Invariant p s) start_inv (fun _ _ _ _ inv => tick_inv inv)
    size_polyBounded (fun _ _ _ _ inv => size_bound inv)).1

theorem reduced_poly : ComputableInPolyTime reduced I I :=
  (Feedback.bare_poly.comp close_poly.snd').prod (snd F Ts)

theorem run_poly : ComputableInPolyTime run I O := Partial.run_poly.comp reduced_poly

theorem refutes_poly : ComputableInPolyTime refutes I B := beq run_poly (const (some false))

#print axioms skips_poly
#print axioms firstFresh_poly
#print axioms close_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure
