import ResidualPhaseProductResolutionDecision
import ResidualPhaseProductPlanNative

namespace CanonicalResidual.ProjectionWidth.ProductResolution

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open ProductZone (Board board solvable)
open ProductPlan (Table Scan)
open SharedProduct (Prepared short)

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

set_option maxHeartbeats 900000

theorem faces_poly (n : Nat) : ComputableInPolyTime (faces n) R encCNF := by
  induction n with
  | zero => exact const [[]]
  | succ n ih =>
    let P := encPair L encCNF
    let q := fst P R
    have mapped := mapWithInput (f := fun (p : Literal Nat × CNF Nat) r => p.1 :: r)
      (snd L encCNF) (cons' q.fst' (snd P R))
    have all := listAppend' (snd L encCNF) mapped
    have tailFaces := ih.comp (tail (encA := L) (encL := R))
    have extend := all.comp ((headD (encA := L) (encL := R) (0,false)).prod tailFaces)
    have result := (beq (id' (encIn := R)) (const [])).ite (const (encOut := encCNF) [[]]) extend
    exact result.of_enc_eq (by intro r; cases r <;> rfl)

private theorem expand_poly : ComputableInPolyTime expand K U := by
  let e := fst E R
  let r := snd E R
  have full := mapWithInput (f := fun (q : Key) r => (q.1,r))
    ((faces_poly 4).comp r) ((fst K R).fst'.prod (snd K R))
  have small := unary_le' ((length_list L).comp r) (const 4)
  exact small.ite full (cons' id' (const []))

theorem candidates_poly : ComputableInPolyTime candidates U U :=
  (AutarkyProfile.dedup_poly K).comp
    (flatMapWithInput (f := fun (_ : List Key) q => expand q) id' (expand_poly.comp (snd U K)))

private theorem subsetCheck_poly :
    ComputableInPolyTime (fun q : Clause Nat × Clause Nat => ProductPlan.subsetCheck q.1 q.2)
      (encPair R R) encBool := by
  let P := encPair R R
  exact allWithInput (test := fun (q : Clause Nat × Clause Nat) l => q.2.contains l)
    (fst R R) (contains (fst P L).snd' (snd P L))

private theorem subsumes_poly :
    ComputableInPolyTime (fun q : Key × Key => subsumes q.1 q.2) (encPair K K) encBool := by
  let q := fst K K
  let p := snd K K
  exact bool_and' (beq p.fst' q.fst') (subsetCheck_poly.comp (p.snd'.prod q.snd'))

private theorem known_poly :
    ComputableInPolyTime (fun q : List Key × Key => known q.1 q.2) (encPair U K) encBool := by
  let P := encPair U K
  exact anyWithInput (test := fun (q : List Key × Key) p => subsumes q.2 p)
    (fst U K) (subsumes_poly.comp ((fst P K).snd'.prod (snd P K)))

private theorem splits_poly :
    ComputableInPolyTime (fun q : List Key × Key => splits q.1 q.2) (encPair U K) encBool := by
  let P := encPair U K
  let q := fst P encNat
  let v := snd P encNat
  have child (b : Bool) : ComputableInPolyTime
      (fun p : (List Key × Key) × Nat => known p.1.1 (p.1.2.1,(p.2,b)::p.1.2.2))
      (encPair P encNat) encBool :=
    known_poly.comp (q.fst'.prod (q.snd'.fst'.prod (cons' (v.prod (const b)) q.snd'.snd')))
  exact anyWithInput (test := fun (q : List Key × Key) v =>
    known q.1 (q.2.1,(v,false)::q.2.2) && known q.1 (q.2.1,(v,true)::q.2.2))
    (snd U K).fst'.fst' (bool_and' (child false) (child true))

theorem passes_poly :
    ComputableInPolyTime (fun q : List Key × List Key => passes q.1 q.2) (encPair U U) U := by
  let P := encPair U U
  let args := (fst P K).snd'.prod (snd P K)
  exact filterWithInput (test := fun (q : List Key × List Key) p => known q.2 p || splits q.2 p)
    (fst U U) (bool_or' (known_poly.comp args) (splits_poly.comp args))

private theorem seed_poly :
    ComputableInPolyTime (fun q : List Key × Table => seed q.1 q.2) (encPair U T) U := by
  let P := encPair U T
  let Q := encPair P K
  let record := snd Q Record
  let target := (fst Q Record).snd'
  let saved := record.fst'
  have same := beq saved.fst' target.fst'
  have good := beq record.snd' (const (some true))
  have sub := subsetCheck_poly.comp (saved.snd'.prod target.snd')
  have test : ComputableInPolyTime
      (fun q : ((List Key × Table) × Key) × (Key × Option Bool) => ProductPlan.coversYes q.1.2 q.2)
      (encPair Q Record) encBool := bool_and' (bool_and' same good) sub
  have found := anyWithInput (test := fun (q : (List Key × Table) × Key) x => ProductPlan.coversYes q.2 x)
    (fst P K).snd' test
  exact filterWithInput (test := fun (q : List Key × Table) p => q.2.any (ProductPlan.coversYes p))
    (fst U T) found

private theorem saturate_poly :
    ComputableInPolyTime (fun q : List Key × List Key => saturate q.1 q.2) (encPair U U) U := by
  let p := fst U U
  let s := snd U U
  have steps := unary_sub' ((length_list K).comp p) ((length_list K).comp s)
  have bound : PolyBounded (fun q : List Key × List Key => (encPair U U q).length)
      (fun q => (U q.1).length) := p.polyBounded_length
  have growth (q : List Key × List Key) (xs : List Key) :
      (U (passes q.1 xs)).length ≤ (U xs).length + (U q.1).length :=
    (length_encList_sublist K List.filter_sublist).trans (Nat.le_add_left _ _)
  exact iterateWith_of_bounded_growth (step := passes) p steps s passes_poly bound growth

theorem closure_poly :
    ComputableInPolyTime (fun q : List Key × Table => closure q.1 q.2) (encPair U T) U :=
  saturate_poly.comp ((fst U T).prod seed_poly)

theorem addFacts_poly :
    ComputableInPolyTime (fun q : List Key × Table => addFacts q.1 q.2) (encPair U T) T := by
  have mark : ComputableInPolyTime (fun k : Key => (k,some true)) K Record :=
    id'.prod (const (some true))
  exact listAppend' (snd U T) ((map mark).comp closure_poly)

theorem enrich_poly : ComputableInPolyTime enrich U T :=
  addFacts_poly.comp (candidates_poly.prod ProductPlan.solveKeys_poly)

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

end CanonicalResidual.ProjectionWidth.ProductResolution

#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.candidates_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.closure_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.summarize_poly
