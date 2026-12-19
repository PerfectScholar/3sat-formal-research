import ResidualNAEQuadraticCliqueSymmetricPairExceptionStorage
import ResidualNAEQuadraticCliqueSymmetricPairRootNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 290000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encKeys
private abbrev Kss := encList Ks
private abbrev Ws := encList encCoupling
private abbrev D := encPair Ws Ks
private abbrev Q := encPair K K
private abbrev R := encPair D Q
private abbrev J := encPair R K
private abbrev T := encPair K Q
private abbrev Z := encPair D T
private abbrev S := encState
private abbrev H := encPair Ws S
private abbrev X := List Coupling × List Key
private abbrev ClassesCode := encPair Ks Ks
private abbrev V := encPair (encPair I I) (encPair I (encPair I I))
private abbrev M := encPair ClassesCode V

private theorem bias_poly : ComputableInPolyTime
    (fun q : List Coupling × (Key × Key) => bias q.1 q.2.1 q.2.2) (encPair Ws Q) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem penalty_poly : ComputableInPolyTime
    (fun q : List Coupling × Key => penalty q.1 q.2) (encPair Ws K) I :=
  intBin_mul' (const (-2)) lock_poly

private theorem apart_at_poly : ComputableInPolyTime
    (fun q : (X × (Key × Key)) × Key => apartAt q.1.1.1 q.1.2.1 q.1.2.2 q.2) J B := by
  let env := fst R K
  let w := snd R K
  let p := env.snd'.fst'
  let q := env.snd'.snd'
  let es := env.fst'.fst'
  let l := bias_poly.comp (es.prod (p.prod w))
  let r := bias_poly.comp (es.prod (q.prod w))
  exact bool_and' (bool_and' (bool_not.comp (beq w p)) (bool_not.comp (beq w q)))
    (bool_not.comp (beq l r))

theorem similar_poly : ComputableInPolyTime
    (fun q : X × (Key × Key) => similar q.1.1 q.1.2 q.2.1 q.2.2) R B := by
  let es := (fst D Q).fst'
  let qq := snd D Q
  let p := penalty_poly.comp (es.prod qq.fst')
  let q := penalty_poly.comp (es.prod qq.snd')
  have compare := allWithInput (test := fun (q : X × (Key × Key)) x => !(apartAt q.1.1 q.2.1 q.2.2 x))
    (fst D Q).snd' (bool_not.comp apart_at_poly)
  exact bool_and' (beq p q) compare

private theorem first_poly : ComputableInPolyTime first Ks K :=
  listGetDWithInput id' (const (encOut := encUnary) 0) (0,0)

private theorem second_poly : ComputableInPolyTime second Ks K :=
  listGetDWithInput id' (const (encOut := encUnary) 1) (0,0)

private theorem same_as_first_poly : ComputableInPolyTime
    (fun p : X × Key => similar p.1.1 p.1.2 (first p.1.2) p.2) (encPair D K) B := by
  let ctx := fst D K
  exact similar_poly.comp (ctx.prod ((first_poly.comp ctx.snd').prod (snd D K)))

private theorem other_class_poly : ComputableInPolyTime (fun p : X => otherClass p.1 p.2) D Ks :=
  filterWithInput (test := fun (p : X) q => !(similar p.1 p.2 (first p.2) q))
    (snd Ws Ks) (bool_not.comp same_as_first_poly)

private theorem third_poly : ComputableInPolyTime (fun p : X => third p.1 p.2) D (encOption K) := by
  let P := encPair D Ks
  let ctx := fst P K
  let y := first_poly.comp ctx.snd'
  have test : ComputableInPolyTime (fun q : (X × List Key) × Key =>
      !(similar q.1.1.1 q.1.1.2 (first q.1.2) q.2)) (encPair P K) B :=
    bool_not.comp (similar_poly.comp (ctx.fst'.prod (y.prod (snd P K))))
  have scan : ComputableInPolyTime (fun p : X × List Key =>
      p.2.find? (fun q => !(similar p.1.1 p.1.2 (first p.2) q))) P (encOption K) :=
    findWithInput (snd D Ks) test
  have prepare : ComputableInPolyTime (fun p : X => (p,otherClass p.1 p.2)) D P :=
    (id' (encIn := D)).prod other_class_poly
  exact (scan.comp prepare).of_enc_eq (fun _ => rfl)

private theorem witness_poly : ComputableInPolyTime
    (fun p : X × (Key × Key) => witness p.1.1 p.1.2 p.2.1 p.2.2) R Ks := by
  let found := findWithInput (test := fun (q : X × (Key × Key)) p => apartAt q.1.1 q.2.1 q.2.2 p)
    (fst D Q).snd' apart_at_poly
  have result := optionElimWithInput (body := fun (_ : X × (Key × Key)) q => [q])
    found (const []) (cons' (snd R K) (const []))
  exact result.of_enc_eq (fun p => by unfold witness; cases p.1.2.find? _ <;> rfl)

private theorem pack_triple_poly : ComputableInPolyTime
    (fun p : X × (Key × Key × Key) => packTriple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) Z Ks := by
  let ctx := fst D T
  let x := (snd D T).fst'
  let y := (snd D T).snd'.fst'
  let z := (snd D T).snd'.snd'
  let head := cons' x (cons' y (cons' z (const [])))
  let a := witness_poly.comp (ctx.prod (x.prod y))
  let b := witness_poly.comp (ctx.prod (x.prod z))
  let c := witness_poly.comp (ctx.prod (y.prod z))
  let joined := listAppend' (listAppend' (listAppend' head a) b) c
  let left := (fst (encPair Z K) K).snd'
  let right := snd (encPair Z K) K
  exact eraseDupsByWithInput (r := fun (_ : X × (Key × Key × Key)) p q => p == q) joined (beq left right)

theorem obstruction_poly : ComputableInPolyTime (fun p : X => obstruction p.1 p.2) D (encOption Ks) := by
  let ctx := fst D K
  let x := first_poly.comp ctx.snd'
  let y := first_poly.comp (other_class_poly.comp ctx)
  let prepare := ctx.prod (x.prod (y.prod (snd D K)))
  exact optionMapWithInput (f := fun (p : X) z => packTriple p.1 p.2 (first p.2) (first (otherClass p.1 p.2)) z)
    third_poly (pack_triple_poly.comp prepare)

theorem model_poly : ComputableInPolyTime (fun p : X => model p.1 p.2) D M := by
  let left := filterWithInput (test := fun (p : X) q => similar p.1 p.2 (first p.2) q)
    (snd Ws Ks) same_as_first_poly
  let data := left.prod other_class_poly
  let es := fst Ws ClassesCode
  let cs := snd Ws ClassesCode
  let a := first_poly.comp cs.fst'
  let b := first_poly.comp cs.snd'
  let c := second_poly.comp cs.fst'
  let d := second_poly.comp cs.snd'
  let da := penalty_poly.comp (es.prod a)
  let db := penalty_poly.comp (es.prod b)
  let aa := bias_poly.comp (es.prod (a.prod c))
  let bb := bias_poly.comp (es.prod (b.prod d))
  let ab := bias_poly.comp (es.prod (a.prod b))
  have weights : ComputableInPolyTime (fun q : List Coupling × Classes =>
      ((penalty q.1 (first q.2.1),penalty q.1 (first q.2.2)),
        bias q.1 (first q.2.1) (second q.2.1),bias q.1 (first q.2.2) (second q.2.2),
        bias q.1 (first q.2.1) (first q.2.2))) (encPair Ws ClassesCode) V :=
    (da.prod db).prod (aa.prod (bb.prod ab))
  exact (((snd Ws ClassesCode).prod weights).comp ((fst Ws Ks).prod data)).of_enc_eq (fun _ => rfl)

private theorem remain_poly : ComputableInPolyTime (fun q : List Key × List Key => remain q.1 q.2)
    (encPair Ks Ks) Ks := by
  let R := encPair Ks Ks
  let test := bool_not.comp (contains (fst R K).snd' (snd R K))
  exact filterWithInput (test := fun (q : List Key × List Key) r => !(q.2.contains r))
    (fst Ks Ks) test

theorem harvest_poly : ComputableInPolyTime (fun q : List Coupling × State => harvest q.1 q.2) H S := by
  let query := (fst Ws S).prod (snd Ws S).fst'
  let ans := obstruction_poly.comp query
  let p := fst H Ks
  let b := snd H Ks
  let tail := remain_poly.comp (p.snd'.fst'.prod b)
  let stack := cons' b p.snd'.snd'
  exact optionElimWithInput (body := fun (p : List Coupling × State) b => (remain p.2.1 b,b::p.2.2))
    ans (snd Ws S) (tail.prod stack)

theorem run_poly : ComputableInPolyTime (fun p : X => run p.1 p.2) D S := by
  let n : PolyBounded (fun p : X => (D p).length) (fun p : X => (D p).length) := PolyBounded.self
  let len (m : X → Nat) (bound : PolyBounded (fun p : X => (D p).length) m) :=
    ((PolyBounded.const 2).mul bound).add (.const 1)
  let keyList := len _ n
  let tail := len _ (n.mul keyList)
  let blocks := n.mul (len _ ((PolyBounded.const 6).mul keyList))
  have cap : PolyBounded (fun p : X => (D p).length) (fun p => packingCap (D p).length) := tail.add blocks
  let count := (length_list K).comp (snd Ws Ks)
  let init := (snd Ws Ks).prod (const (encOut := Kss) [])
  let step := harvest_poly.comp ((fst D S).fst'.prod (snd D S))
  exact iterateWith (par := id) (step := fun (p : X) s => harvest p.1 s) id' count init step cap
    (fun p i hi => storage_reachable p.1 p.2 i (D p).length hi (length_le_encPair_right ..))

#print axioms similar_poly
#print axioms obstruction_poly
#print axioms model_poly
#print axioms harvest_poly
#print axioms run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
