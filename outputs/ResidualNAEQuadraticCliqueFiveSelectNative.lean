import ResidualNAEQuadraticCliqueFiveSelectEntry
import ResidualNAEQuadraticCliqueFiveNative
import ResidualNAEQuadraticCliqueFourSelectSolveNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 256
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev Q := encPair U E
private abbrev X := encOption E
private abbrev O := encOption encBool
private abbrev Ps := encPair FourBoundary.encPorts N
private abbrev S := encPair encBool encFace
private abbrev M := encPair FourBoundary.encProfile FourBoundary.encProfile
private abbrev R := encPair (encOption M) Ws
private abbrev Rs := encList R
private abbrev RR := encPair Rs R
private abbrev K := FourBoundary.Select.encKey
private abbrev D := encPair K R
private abbrev Ds := encList D

attribute [local irreducible] numerator in
private theorem value_poly (k : State) : ComputableInPolyTime (fun r : Record => value r k) R I := by
  let num := FiveBoundary.num_poly.comp ((snd R M).prod (const (encOut := S) k))
  have eval := optionElimWithInput (body := fun (_ : Record) m => numerator m k)
    (fst (encOption M) Ws) (const 0) num
  exact eval.of_enc_eq (fun r => by cases h : r.1 <;> simp [value,h])

attribute [local irreducible] value in
private theorem axis_mass_poly (k : State) : ComputableInPolyTime (fun rs => axisMass rs k) Rs N :=
  binary_sum.comp (map (intBin_natAbs.comp (value_poly k)))

attribute [local irreducible] axisMass value in
private theorem pack_poly (ks : List State) : ComputableInPolyTime
    (fun q : List Record × Record => pack (axisMass q.1) (value q.2) ks) RR I := by
  induction ks with
  | nil => exact const 0
  | cons k ks tail =>
    let amount := intBin_natCast.comp ((axis_mass_poly k).comp (fst Rs R))
    let radix := intBin_add' (intBin_mul' (const 2) amount) (const 1)
    exact intBin_add' ((value_poly k).comp (snd Rs R)) (intBin_mul' radix tail)

private theorem covered_poly : ComputableInPolyTime covered R N := by
  let ws := (fst R M).snd'
  have count := optionElimWithInput (body := fun (r : Record) (_ : Profile) => r.2.length)
    (fst (encOption M) Ws) (const 0) ((length_list_binary W).comp ws)
  exact count.of_enc_eq (fun r => by cases h : r.1 <;> simp [covered,h])

attribute [local irreducible] pack covered in
private theorem decorated_poly : ComputableInPolyTime decorated Rs Ds := by
  let r := snd Rs R
  let k := (pack_poly highMasks).prod (covered_poly.comp r)
  exact mapWithInput (f := fun rs row => (key rs row,row)) (id' (encIn := Rs)) (k.prod r)

private theorem packed_mass_poly : ComputableInPolyTime packedMass Ds N :=
  binary_sum.comp (map (intBin_natAbs.comp (fst K R).fst'))

private theorem scalar_cap_poly : ComputableInPolyTime scalarCap U U := by
  let t := unary_add' (unary_mul' (const 3) (id' (encIn := U))) (const 2)
  let sq := unary_mul' t t
  exact (unary_mul' (unary_mul' sq sq) t).of_enc_eq (fun n => by simp [scalarCap]; ring)

attribute [local irreducible] scalarCap packedMass FourBoundary.Select.box FourBoundary.Select.best decorated in
theorem choose_poly : ComputableInPolyTime (fun q : Nat × Nat × List Record => choose q.1 q.2.1 q.2.2)
    (encPair U (encPair U Rs)) Rs := by
  let cap := fst U (encPair U Rs)
  let rows := (snd U (encPair U Rs)).fst'
  let ds := decorated_poly.comp (snd U (encPair U Rs)).snd'
  let bound := binary_min_unary' (scalar_cap_poly.comp cap) (packed_mass_poly.comp ds)
  let cells := FourBoundary.Select.box_poly.comp (bound.prod rows)
  exact (map (snd K R)).comp ((FourBoundary.Select.best_poly (fst K R)).comp (cells.prod ds))

private theorem restrict_poly : ComputableInPolyTime (fun q : List Record × List Record => restrict q.1 q.2)
    (encPair Rs Rs) Rs := by
  let input := encPair Rs Rs
  let chosen := (fst input R).fst'
  let row := snd input R
  let offer := (contains chosen row).ite row.fst' (const none)
  exact mapWithInput (f := fun (q : List Record × List Record) r => (if q.1.contains r then r.1 else none,r.2))
    (snd Rs Rs) (offer.prod row.snd')

attribute [local irreducible] records assemble choose restrict in
private theorem selected_raw_poly : ComputableInPolyTime (fun q : (Nat × Energy) × Names =>
    selectedRaw (128*q.1.1) q.1.1 q.1.2 q.2) (encPair Q Ps) E := by
  let q := fst Q Ps
  let p := snd Q Ps
  let e := q.snd'
  let clauses := q.fst'
  let rs := FiveBoundary.records_poly.comp ((clauses.prod p).prod e.snd')
  let cap := unary_mul' (const 128) clauses
  let rows := (length_list W).comp e.snd'
  let chosen := choose_poly.comp (cap.prod (rows.prod rs))
  exact FiveBoundary.assemble_poly.comp (p.prod (e.fst'.prod (restrict_poly.comp (chosen.prod rs))))

attribute [local irreducible] Budget.normalize selectedRaw in
theorem rewrite_at_poly : ComputableInPolyTime (fun q : (Nat × Energy) × Names =>
    rewriteAt q.1.1 q.1.2 q.2) (encPair Q Ps) X := by
  let ready := normalize_poly.comp selected_raw_poly
  let a := fst E E
  let b := snd E E
  let short := binary_lt' ((length_list_binary W).comp a.snd') ((length_list_binary W).comp b.snd')
  have finish := short.ite_decide ((optionSome E).comp a) (const none)
  exact finish.comp (ready.prod (fst Q Ps).snd')

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun q : Nat × Energy => next q.1 q.2) Q X :=
  findSome_poly (offer := fun (q : Nat × Energy) p => rewriteAt q.1 q.2 p)
    (FiveBoundary.candidates_poly.comp (snd U E).snd') rewrite_at_poly

attribute [local irreducible] next FourBoundary.Closure.run in
private theorem follow_poly : ComputableInPolyTime (fun q : Nat × Energy => follow q.1 q.2) Q O := by
  let applyRun := FourBoundary.Closure.run_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have result := optionElimWithInput (body := fun (q : Nat × Energy) r => FourBoundary.Closure.run q.1 r)
    next_poly (const none) applyRun
  exact result.of_enc_eq (fun q => by cases h : next q.1 q.2 <;> simp [follow,h])

attribute [local irreducible] PairBoundary.run follow in
private theorem after_closed_poly : ComputableInPolyTime (fun q : Nat × Energy => afterClosed q.1 q.2) Q O :=
  FourBoundary.or_else_poly PairBoundary.run_poly follow_poly

attribute [local irreducible] TripleBoundary.run FourBoundary.Closure.close afterClosed in
private theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O :=
  FourBoundary.or_else_poly TripleBoundary.run_poly
    (after_closed_poly.comp ((fst U E).prod FourBoundary.Closure.close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have result := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms choose_poly
#print axioms rewrite_at_poly
#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select
