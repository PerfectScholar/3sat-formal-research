import ResidualPhaseProductAlphabetDecision
import ResidualPhaseProductResolutionNative

namespace CanonicalResidual.ProjectionWidth.ProductAlphabet

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open SharedProduct (Prepared short)
open ProductZone (Entry Board board solvable)
open ProductPlan (Table Scan)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair (encList encNat) F
private abbrev K := encPair E R
private abbrev U := encList K
private abbrev J := encPair U E
private abbrev A := encOption encBool
private abbrev T := encList (encPair K A)
private abbrev B := encList E
private abbrev S := encPair B T
private abbrev D := encPair encCNF F

set_option maxHeartbeats 900000

theorem entries_poly : ComputableInPolyTime entries U B :=
  (AutarkyProfile.dedup_poly E).comp (map (fst E R))

private theorem offered_poly :
    ComputableInPolyTime (fun q : List Key × Entry => offered q.1 q.2) J U := by
  exact filterWithInput (test := fun (q : List Key × Entry) p => p.1 == q.2)
    (fst U E) (beq (snd J K).fst' (fst J K).snd')

theorem alphabet_poly :
    ComputableInPolyTime (fun q : List Key × Entry => alphabet q.1 q.2) J R := by
  have all : ComputableInPolyTime (fun xs : List Key => xs.flatMap Prod.snd) U R :=
    flatMapWithInput (f := fun (_ : List Key) q => q.2) id' (snd U K).snd'
  exact (AutarkyProfile.dedup_poly L).comp (all.comp offered_poly)

private theorem words_poly :
    ComputableInPolyTime (fun q : List Key × Entry => words q.1 q.2) J U :=
  mapWithInput (f := fun (q : List Key × Entry) r => (q.2,r))
    ((ConsequenceClosure.shortWords_poly L 4).comp alphabet_poly)
    ((fst J R).snd'.prod (snd J R))

private theorem overflow_poly : ComputableInPolyTime overflow U U :=
  filter (unary_lt' (const 4) ((length_list L).comp (snd E R)))

theorem extend_poly : ComputableInPolyTime extend U U := by
  have all := flatMapWithInput (f := fun (qs : List Key) e => words qs e) entries_poly words_poly
  exact (AutarkyProfile.dedup_poly K).comp (listAppend' overflow_poly all)

theorem enrich_poly : ComputableInPolyTime enrich U T :=
  ProductResolution.addFacts_poly.comp (extend_poly.prod ProductPlan.solveKeys_poly)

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

end CanonicalResidual.ProjectionWidth.ProductAlphabet

#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.alphabet_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.extend_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.summarize_poly
