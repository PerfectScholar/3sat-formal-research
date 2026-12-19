import ResidualLocalPrimeProjectionContraction

namespace CanonicalResidual.LocalClauseRepair.PrimeProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryProjection (learned learned_poly shape shape_poly replaceWith replaceWith_poly bits)
open HornProjection (Plan prepare prepare_poly canonical canonical_poly)
open PhaseJoin.Cofactor.HornBlock.Orientation (checks checks_poly)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev O := PinSummary.ExteriorScope.GuardImplicationTable.encOracle
private abbrev Os := encList O
private abbrev Table := PinSummary.ExteriorScope.GuardImplicationTable.Oracle
private abbrev A := encPair Os C
private abbrev X := encPair Os R
private abbrev J := encPair C R
private abbrev U := encOption C

theorem erase_poly : ComputableInPolyTime (fun x : Clause Nat × Literal Nat => erase x.1 x.2)
    (encPair R L) R := by
  let arg := encPair R L
  let item := snd arg L
  let avoid := (fst arg L).snd'
  exact filterWithInput (test := fun (x : Clause Nat × Literal Nat) l => l != x.2)
    (fst R L) (bool_not.comp (beq item avoid))

attribute [local irreducible] erase learned in
theorem removeIf_poly : ComputableInPolyTime
    (fun x : (List Table × Clause Nat) × Literal Nat => removeIf x.1.1 x.1.2 x.2) (encPair X L) R := by
  let arg := fst X L
  let fewer := erase_poly.comp (arg.snd'.prod (snd X L))
  let implied := learned_poly.comp (arg.fst'.prod fewer)
  exact ite' implied fewer arg.snd'

attribute [local irreducible] removeIf in
theorem shrink_poly : ComputableInPolyTime (fun x : List Table × Clause Nat => shrink x.1 x.2) X R := by
  let start := (AutarkyProfile.dedup_poly L).comp (snd Os R)
  exact foldlWith_of_bounded_growth (step := removeIf) (fst Os R) start start removeIf_poly
    (growth := fun _ => 0) (PolyBounded.const 0)
    (fun x state value _ => by
      simpa only [Nat.add_zero] using length_encList_sublist L (removeIf_sublist x.1 state value))

attribute [local irreducible] shrink in
theorem basisWith_poly : ComputableInPolyTime basisWith A C := by
  let args := (fst A R).fst'.prod (snd A R)
  exact (AutarkyProfile.dedup_poly R).comp
    (mapWithInput (f := fun (p : Plan) r => shrink p.1 r) (snd Os C) (shrink_poly.comp args))

attribute [local irreducible] basisWith prepare in
theorem basis_poly : ComputableInPolyTime basis J C := basisWith_poly.comp prepare_poly

attribute [local irreducible] checks basis TwoSAT.solve in
theorem recognizes_poly : ComputableInPolyTime recognizes J B :=
  TwoSAT.computableInPolyTime_solve.comp (checks_poly.comp basis_poly)

attribute [local irreducible] canonical basis replaceWith in
theorem replaced_poly : ComputableInPolyTime replaced J C := by
  let clean := canonical_poly.comp ((id' (encIn := J)).prod basis_poly)
  exact replaceWith_poly.comp (id'.prod clean)

attribute [local irreducible] bits in
theorem admitReduction_poly : ComputableInPolyTime (fun x : Job × CNF Nat => admitReduction x.1 x.2)
    (encPair J C) U := by
  let before := (encoding_length C).comp (fst J C).fst'
  let after := (encoding_length C).comp (snd J C)
  let small := unary_lt' after before
  exact (ite_decide small ((optionSome C).comp (snd J C)) (const none)).of_enc_eq
    (fun _ => by simp [admitReduction,bits])

attribute [local irreducible] shape admitReduction replaced in
theorem project_poly : ComputableInPolyTime project J U :=
  ite' shape_poly (admitReduction_poly.comp (id'.prod replaced_poly)) (const none)

attribute [local irreducible] project in
theorem pick_poly : ComputableInPolyTime pick C U :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (id' (encIn := C)) project_poly

attribute [local irreducible] pick in
theorem step_poly : ComputableInPolyTime step C C := optionGetDWithInput pick_poly id'

attribute [local irreducible] step in
theorem saturate_poly : ComputableInPolyTime saturate C C :=
  iterateWith (par := fun f : CNF Nat => f) (step := fun _ => step) id' (encoding_length C) id'
    (step_poly.comp (snd C C)) PolyBounded.self (fun f n _ => iteration_bits f n)

def run (f : CNF Nat) : Option Bool :=
  (HornProjection.run f).orElse (fun _ => HornProjection.finish (saturate f))

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : HornProjection.run f with
  | none =>
    have found : HornProjection.finish (saturate f) = some b := by simpa [run,prior] using answer
    exact (HornProjection.finish_exact found).trans (saturate_exact f)
  | some v => exact HornProjection.run_exact (prior.trans (by simpa [run,prior] using answer))

theorem run_extends {f : CNF Nat} {b : Bool} (old : HornProjection.run f = some b) : run f = some b := by
  simp [run,old]

attribute [local irreducible] HornProjection.run saturate in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let dispatch := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    HornProjection.run_poly (HornProjection.finish_poly.comp saturate_poly) ((optionSome B).comp (snd C B))
  exact dispatch.of_enc_eq (fun f => by cases h : HornProjection.run f <;> simp [run,h])

end CanonicalResidual.LocalClauseRepair.PrimeProjection
