import ResidualBinaryBankScopedDenialDecision
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input encInput touches)
open BoundedInputResolution (opposite)
open TernaryPairs (opposite_poly touches_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev P := encPair encNat encNat
private abbrev X := encInput
private abbrev G := encPair R R
private abbrev Gs := encList G
private abbrev E := encPair R Gs
private abbrev Es := encList E
private abbrev D := encPair Es X
private abbrev O := encOption B

theorem fixedTrue_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => fixedTrue p.1 p.2) G B := by
  exact anyWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains (opposite l))
    (snd R R) (contains (fst G L).fst' (opposite_poly.comp (snd G L)))

theorem reduceRow_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => reduceRow p.1 p.2) G (encOption R) := by
  let body := TernaryTriples.remaining_poly
  let short := unary_le' ((length_list L).comp body) (const (encOut := encUnary) 2)
  let discard := bool_or' fixedTrue_poly (bool_not.comp short)
  exact discard.ite (const (encOut := encOption R) none) ((optionSome R).comp body)

theorem record_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => record p.1 p.2) G (encOption G) :=
  optionMapWithInput (f := fun (p : Clause Nat × Clause Nat) v => (p.2,v)) reduceRow_poly
    ((fst G R).snd'.prod (snd G R))

theorem tagged_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => tagged p.1 p.2) (encPair C R) Gs := by
  let K := encPair C R
  exact TernaryTriples.filterMapWith (model := fun (p : CNF Nat × Clause Nat) r => record p.2 r)
    (fst C R) (record_poly.comp ((fst K R).snd'.prod (snd K R)))

theorem tests_poly : ComputableInPolyTime tests C C :=
  BinaryBankHull.catalogue_poly.comp (cons' id' (const []))

theorem cache_poly : ComputableInPolyTime cache C Es := by
  let query := snd C R
  let row := tagged_poly.comp (id' (encIn := encPair C R))
  exact mapWithInput (f := fun f q => (q,tagged f q)) tests_poly (query.prod row)

theorem visibleCore_poly : ComputableInPolyTime
    (fun p : List GuardedRow × (Nat × Nat) => visibleCore p.1 p.2) (encPair Gs P) C := by
  let K := encPair Gs P
  let endpoints := (fst K G).snd'
  let premise := (snd K G).fst'
  let eligible := bool_not.comp (touches_poly.comp (endpoints.prod premise))
  let chosen := filterWithInput (test := fun (p : List GuardedRow × (Nat × Nat)) (e : GuardedRow) => !touches p.2 e.1)
    (fst Gs P) eligible
  exact (map (snd R R)).comp chosen

theorem frame_poly : ComputableInPolyTime
    (fun p : List Entry × (Nat × Nat) => frame p.1 p.2) (encPair Es P) C := by
  let K := encPair Es P
  let rows := (snd K E).snd'
  let ends := (fst K E).snd'
  let core := visibleCore_poly.comp (rows.prod ends)
  let rejection := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp core)
  let kept := filterWithInput (test := fun (p : List Entry × (Nat × Nat)) e => denied p.2 e)
    (fst Es P) rejection
  exact (map (fst R Gs)).comp kept

theorem banks_poly : ComputableInPolyTime (fun p : List Entry × Input => banks p.1 p.2) D (encList C) := by
  let input := snd Es X
  let base := frame_poly.comp ((fst Es X).prod input.snd')
  let K := encPair C (encList C)
  let append := mapWithInput (f := fun (p : CNF Nat × Banks) b => p.1 ++ b) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact append.comp (base.prod (JointPivot.pool_poly.comp input))

theorem projectWith_poly : ComputableInPolyTime
    (fun p : List Entry × Input => projectWith p.1 p.2) D (encOption C) :=
  optionMapWithInput (f := fun (p : List Entry × Input) g => finish p.2 g)
    (summary_poly.comp banks_poly) (finish_poly.comp ((fst D C).snd'.prod (snd D C)))

theorem decideWith_poly : ComputableInPolyTime
    (fun p : List Entry × Input => decideWith p.1 p.2) D O := by
  let run := optionElimWithInput (body := fun (_ : List Entry × Input) g => TwoTerminal.finishBinary g)
    projectWith_poly (const (encOut := O) none) (TwoTerminal.finishBinary_poly.comp (snd D C))
  exact run.of_enc_eq (fun p => by unfold decideWith; cases projectWith p.1 p.2 <;> rfl)

attribute [local irreducible] decideWith in
theorem scan_poly : ComputableInPolyTime (fun p : CNF Nat × List Entry => scan p.1 p.2) (encPair C Es) O := by
  let K := encPair C Es
  let data := fst K P
  have args : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) D := data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × (Nat × Nat) =>
      decideWith p.1.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp args
  exact findSome_poly (encA := P) (encO := B) (offer := fun p u => decideWith p.2 (p.1,u))
    (PairUniversalErase.pairs_poly.comp (fst C Es)) test

attribute [local irreducible] scan cache in
theorem probe_poly : ComputableInPolyTime probe C O := by
  have prep : ComputableInPolyTime (fun f : CNF Nat => (f,cache f)) C (encPair C Es) := id'.prod cache_poly
  have search : ComputableInPolyTime (fun f => scan f (cache f)) C O := scan_poly.comp prep
  unfold probe
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite search (const (encOut := O) none)

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly probe_poly TernaryTriples.solve_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

def probeScopedDenial (f : ParityCNF) : Option Bool :=
  (reduce f).bind LearnedFrame.ScopedDenial.solve

theorem probeScopedDenial_exact {f : ParityCNF} {b : Bool} (hit : probeScopedDenial f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.ScopedDenial.solve_sound answer).trans (reduce_exact projected)

theorem probeScopedDenial_poly :
    ComputableInPolyTime probeScopedDenial encParityCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.ScopedDenial.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.ScopedDenial.solve_poly.comp (snd encParityCNF encCNF))
  exact run.of_enc_eq (fun f => by unfold probeScopedDenial; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
