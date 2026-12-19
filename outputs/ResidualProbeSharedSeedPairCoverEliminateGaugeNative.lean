import ResidualProbeSharedSeedPairCoverEliminateGauge
import ResidualProbeSharedSeedPairCoverEliminatePolarityNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encPair B (encPair B B)
private abbrev Two := encPair B B
private abbrev Four := encPair Two Two
private abbrev Eight := encPair Four Four
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev Index := encPair N U

set_option maxRecDepth 22000
set_option maxHeartbeats 3800000
attribute [local irreducible] ComputableInPolyTime

private theorem singleOption_poly : ComputableInPolyTime Option.toList (encOption N) Ns := by
  let singleton := cons' (snd (encOption N) N) (const (encOut := Ns) [])
  exact (optionElimWithInput (body := fun _ x => [x]) (id' (encIn := encOption N)) (const []) singleton).of_enc_eq
    (fun o => by cases o <;> rfl)

theorem key_poly :
    ComputableInPolyTime (fun p : List Nat × Bits => key p.1 p.2) (encPair Ns W) Ns := by
  let d := encPair Ns W
  let scope := fst Ns W
  let w := snd Ns W
  let tail := ComputableInPolyTime.tail (encA := N) (encL := Ns)
  let one := singleOption_poly.comp (ComputableInPolyTime.head? (encL := Ns) N)
  let l := w.fst'.ite (one.comp scope) (const [])
  let m := w.snd'.fst'.ite ((one.comp tail).comp scope) (const [])
  let r := w.snd'.snd'.ite (((one.comp tail).comp tail).comp scope) (const [])
  refine (listAppend' (listAppend' l m) r).of_enc_eq ?_
  intro p
  rcases p with ⟨_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩,w⟩ <;> rfl

theorem truth_poly : ComputableInPolyTime truth T Eight := by
  let data := encPair T W
  let w := snd T W
  let t := fst T W
  let local_ := key_poly.comp (t.fst'.prod w)
  let read := read_poly.comp (local_.prod t)
  let bit := beq read (const (encIn := data) (encOut := N) 0)
  let cell (a b c : Bool) := bit.comp ((id' (encIn := T)).prod (const (encOut := W) (a,b,c)))
  let band (a : Bool) := ((cell a false false).prod (cell a false true)).prod
    ((cell a true false).prod (cell a true true))
  exact (band false).prod (band true)

private theorem normals_poly : ComputableInPolyTime normals Eight (encList W) :=
  ComputableInPolyTime.of_finite _

private theorem equation_poly :
    ComputableInPolyTime (fun p : List Nat × Bits => equation p.1 p.2) (encPair Ns W) E :=
  encAffineEquation_mk_polyTime N key_poly (const false)

private theorem localRows_poly : ComputableInPolyTime localRows T G := by
  let found := normals_poly.comp truth_poly
  let data := fst T W
  let d := snd T W
  exact mapWithInput (f := fun (t : Table) b => equation t.1 b) found (equation_poly.comp (data.fst'.prod d))

theorem system_poly : ComputableInPolyTime system F G :=
  flatMapWithInput (f := fun (_ : Network) t => localRows t) id' (localRows_poly.comp (snd F T))

private theorem fixed_poly (b : Bool) : ComputableInPolyTime (fun x => fixed x b) N E :=
  encAffineEquation_mk_polyTime N (cons' id' (const [])) (const b)

private theorem request_poly :
    ComputableInPolyTime (fun p : (XORSAT.System × List Nat) × (Nat × Nat) => request p.1.1 p.1.2 p.2)
      (encPair (encPair G Ns) Index) G := by
  let d := encPair G Ns
  let config := fst d Index
  let address := snd d Index
  let previous := (takeUnary N).comp (config.snd'.prod address.snd')
  let before := (map (fixed_poly false)).comp previous
  let pivot := (fixed_poly true).comp address.fst'
  unfold request
  exact listAppend' config.fst' (listAppend' before (cons' pivot (const [])))

theorem anchors_poly : ComputableInPolyTime anchors F Ns := by
  let d := encPair G Ns
  let prepared := system_poly.prod names_poly
  let keys := (zipIdx N).comp (snd G Ns)
  let keep := filterWithInput
    (test := fun (p : XORSAT.System × List Nat) item => XORSAT.solve (request p.1 p.2 item))
    keys (XORSAT.computableInPolyTime_solve.comp request_poly)
  unfold anchors
  exact ((map (fst N U)).comp keep).comp prepared

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let data := anchors_poly.prod (id' (encIn := F))
  let context := fst (encPair Ns F) T
  let tile := snd (encPair Ns F) T
  let pin := context.fst'.prod (const (encOut := Ns) [])
  let each := Polarity.foldTable_poly.comp (pin.prod tile)
  unfold reduce
  exact (mapWithInput (f := fun (p : List Nat × Network) t => Polarity.foldTable (p.1,[]) t)
    (snd Ns F) each).comp data

#print axioms system_poly
#print axioms anchors_poly
#print axioms reduce_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer
