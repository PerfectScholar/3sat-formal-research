import ResidualPhaseProductSeedsDecision
import ResidualPhaseProductAlphabetNative

namespace CanonicalResidual.ProjectionWidth.ProductSeeds

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open SharedProduct (Prepared short)
open ProductZone (Entry Board board solvable formula)
open ProductPlan (Table Scan)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair (encList encNat) F
private abbrev K := encPair E R
private abbrev U := encList K
private abbrev A := encOption encBool
private abbrev Record := encPair K A
private abbrev T := encList Record
private abbrev B := encList E
private abbrev S := encPair B T
private abbrev D := encPair encCNF F

set_option maxHeartbeats 950000

private theorem componentKeys_poly : ComputableInPolyTime componentKeys E U := by
  have forms : ComputableInPolyTime formula E encCNF :=
    listAppend' (snd (encList encNat) F).fst' (snd (encList encNat) F).snd'
  exact mapWithInput (f := fun (e : Entry) r => (e,r)) forms ((fst E R).prod (snd E R))

theorem basis_poly : ComputableInPolyTime basis U U :=
  flatMapWithInput (f := fun (_ : List Key) e => componentKeys e) ProductAlphabet.entries_poly
    (componentKeys_poly.comp (snd U E))

private theorem mark_poly : ComputableInPolyTime mark U T := by
  have row : ComputableInPolyTime (fun q : Key => (q,some true)) K Record :=
    id'.prod (const (some true))
  exact map row

private theorem initial_poly :
    ComputableInPolyTime (fun p : List Key × List Key => initial p.1 p.2) (encPair U U) T :=
  listAppend' (ProductPlan.solveKeys_poly.comp (fst U U)) (mark_poly.comp (snd U U))

private theorem enrichWith_poly :
    ComputableInPolyTime (fun p : List Key × List Key => enrichWith p.1 p.2) (encPair U U) T := by
  have pool := ProductAlphabet.extend_poly.comp (listAppend' (fst U U) (snd U U))
  exact ProductResolution.addFacts_poly.comp (pool.prod initial_poly)

theorem enrich_poly : ComputableInPolyTime enrich U T :=
  enrichWith_poly.comp (id'.prod basis_poly)

private theorem stage_poly :
    ComputableInPolyTime (fun q : Board × CNF Nat => stage q.1 q.2) (encPair B encCNF) S :=
  (fst B encCNF).prod (enrich_poly.comp ProductPlan.schedule_poly)

theorem run_poly : ComputableInPolyTime run D A := by
  have input : ComputableInPolyTime (fun d : Prepared => (board d,d.2.2)) D (encPair B encCNF) :=
    ProductZone.board_poly.prod (snd encCNF F).snd'
  have out := ProductPlan.classify_poly.comp (stage_poly.prod (snd B encCNF))
  exact (out.comp input).of_enc_eq (fun _ => rfl)

private theorem binary_poly : ComputableInPolyTime Mixed.binary F encBool := by
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))

private theorem prepareInput_poly :
    ComputableInPolyTime (fun p : Phases => SharedProduct.prepare (Implicate.pair p)) F D :=
  SharedProduct.prepare_poly.comp Implicate.pair_poly

theorem recognize_poly : ComputableInPolyTime recognize F A :=
  binary_poly.ite (ProductZone.solvable_poly.ite (run_poly.comp prepareInput_poly) (const (some true))) (const none)

private theorem emit_poly : ComputableInPolyTime emit D (encOption encCNF) := by
  have shortPoly : ComputableInPolyTime short D encCNF := listAppend' (fst encCNF F) (snd encCNF F).fst'
  exact (beq run_poly (const (some true))).ite ((optionSome encCNF).comp shortPoly) (const none)

theorem summarize_poly : ComputableInPolyTime summarize F (encOption encCNF) :=
  binary_poly.ite (ProductZone.solvable_poly.ite (emit_poly.comp prepareInput_poly) (const (some [[]]))) (const none)

theorem refutationKey_poly : ComputableInPolyTime refutationKey encCNF K := by
  have block : ComputableInPolyTime (fun f : CNF Nat => (f.distinctVars,([],f))) encCNF E :=
    (CNF.computableInPolyTime_distinctVars encNat).prod ((const ([] : CNF Nat)).prod id')
  exact block.prod (const [])

theorem refuteCNF_poly : ComputableInPolyTime refuteCNF encCNF A := by
  have batch : ComputableInPolyTime (fun q : Key => [q]) K U := cons' id' (const [])
  have answer := ProductPlan.reuse_poly.comp ((enrich_poly.comp batch).prod id')
  exact (answer.comp refutationKey_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ProductSeeds

#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.basis_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.enrich_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.summarize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.refuteCNF_poly
