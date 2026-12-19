import ResidualNAEQuadraticCliqueFourSelectEntry
import ResidualNAEQuadraticCliqueFourSelectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encProfile
private abbrev C := encPair (encOption M) Ws
private abbrev Cs := encList C
private abbrev Ks := encList encKey
private abbrev E := encEnergy
private abbrev Q := encPair U E
private abbrev X := encOption E
private abbrev O := encOption encBool

theorem box_poly : ComputableInPolyTime (fun q : Nat × Nat => box q.1 q.2) (encPair U U) Ks := by
  let G := encPair U U
  let bound := fst U U
  let count := snd U U
  let outer := unary_to_binary.map.comp (unary_range' (unary_add' (unary_mul' (const 2) bound) (const 1)))
  let inner := unary_to_binary.map.comp (unary_range' (unary_add' count (const 1)))
  let prep := fst G N
  let i := snd G N
  let center := intBin_natCast.comp (unary_to_binary.comp prep.fst')
  let charge := intBin_sub' (intBin_natCast.comp i) center
  let row := mapWithInput (f := fun (q : (Nat × Nat) × Nat) n => ((q.2 : Int)-(q.1.1 : Int),n))
    (inner.comp prep) ((charge.comp (fst (encPair G N) N)).prod (snd (encPair G N) N))
  have rowExact : ComputableInPolyTime (fun q : (Nat × Nat) × Nat =>
      (List.range (q.1.2+1)).map fun n => ((q.2 : Int)-(q.1.1 : Int),n)) (encPair G N) Ks :=
    row.of_enc_eq (fun q => by simp)
  have packed := flatMapWithInput (f := fun (q : Nat × Nat) (i : Nat) =>
    (List.range (q.2+1)).map fun n => ((i : Int)-(q.1 : Int),n)) outer rowExact
  exact packed.of_enc_eq (fun q => by simp [box])

attribute [local irreducible] quartic in
private theorem price_poly : ComputableInPolyTime price C encKey := by
  let v := snd C M
  let r := (fst C M).snd'
  have build := optionElimWithInput (body := fun (r : Record) m => (quartic m,r.2.length))
    (fst (encOption M) Ws) (const (0,0))
    ((quartic_poly.comp v).prod ((length_list_binary W).comp r))
  exact build.of_enc_eq (fun r => by cases h : r.1 <;> simp [price,h])

attribute [local irreducible] price in
private theorem charge_mass_poly : ComputableInPolyTime chargeMass Cs N :=
  binary_sum.comp (map (intBin_natAbs.comp price_poly.fst'))

attribute [local irreducible] chargeMass box best in
private theorem choose_poly : ComputableInPolyTime (fun q : Nat × Nat × List Record => choose q.1 q.2.1 q.2.2)
    (encPair U (encPair U Cs)) Cs := by
  let limit := fst U (encPair U Cs)
  let rows := (snd U (encPair U Cs)).fst'
  let rs := (snd U (encPair U Cs)).snd'
  let tight := binary_min_unary' limit (charge_mass_poly.comp rs)
  let cells := box_poly.comp (tight.prod rows)
  exact (best_poly price_poly).comp (cells.prod rs)

private theorem restrict_poly : ComputableInPolyTime (fun q : List Record × List Record => restrict q.1 q.2)
    (encPair Cs Cs) Cs := by
  let R := encPair Cs Cs
  let selected := (fst R C).fst'
  let r := snd R C
  let offer := (contains selected r).ite r.fst' (const none)
  exact mapWithInput (f := fun (q : List Record × List Record) r =>
    (if q.1.contains r then r.1 else none,r.2)) (snd Cs Cs) (offer.prod r.snd')

attribute [local irreducible] records choose restrict assemble in
private theorem selected_raw_poly : ComputableInPolyTime (fun q : (Nat × Energy) × Ports =>
    selectedRaw (64*q.1.1) q.1.1 q.1.2 q.2) (encPair Q encPorts) E := by
  let q := fst Q encPorts
  let p := snd Q encPorts
  let e := q.snd'
  let clauses := q.fst'
  let rs := records_poly.comp ((clauses.prod p).prod e.snd')
  let maxMass := unary_mul' (const 64) clauses
  let rows := (length_list W).comp e.snd'
  let chosen := choose_poly.comp (maxMass.prod (rows.prod rs))
  let kept := restrict_poly.comp (chosen.prod rs)
  exact assemble_poly.comp (p.prod (e.fst'.prod kept))

attribute [local irreducible] Budget.normalize selectedRaw in
theorem rewrite_at_poly : ComputableInPolyTime (fun q : (Nat × Energy) × Ports => rewriteAt q.1.1 q.1.2 q.2)
    (encPair Q encPorts) X := by
  let ready := normalize_poly.comp selected_raw_poly
  let a := fst E E
  let b := snd E E
  let short := binary_lt' ((length_list_binary W).comp a.snd') ((length_list_binary W).comp b.snd')
  have finish := short.ite_decide ((optionSome E).comp a) (const none)
  exact finish.comp (ready.prod (fst Q encPorts).snd')

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun q : Nat × Energy => next q.1 q.2) Q X :=
  findSome_poly (offer := fun (q : Nat × Energy) p => rewriteAt q.1 q.2 p)
    (candidates_poly.comp (snd U E).snd') rewrite_at_poly

attribute [local irreducible] next BoundaryClosure.run in
private theorem follow_poly : ComputableInPolyTime (fun q : Nat × Energy => follow q.1 q.2) Q O := by
  let applied := BoundaryClosure.run_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have result := optionElimWithInput (body := fun (q : Nat × Energy) r => BoundaryClosure.run q.1 r)
    next_poly (const none) applied
  exact result.of_enc_eq (fun q => by cases h : next q.1 q.2 <;> simp [follow,h])

attribute [local irreducible] PairBoundary.run follow in
private theorem after_smaller_poly : ComputableInPolyTime (fun q : Nat × Energy => afterSmaller q.1 q.2) Q O :=
  or_else_poly PairBoundary.run_poly follow_poly

attribute [local irreducible] TripleBoundary.run BoundaryClosure.close afterSmaller in
private theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O :=
  or_else_poly TripleBoundary.run_poly (after_smaller_poly.comp ((fst U E).prod BoundaryClosure.close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have result := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms rewrite_at_poly
#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select
