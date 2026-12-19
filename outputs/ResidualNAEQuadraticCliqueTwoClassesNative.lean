import ResidualNAEQuadraticCliqueTwoClasses
import ResidualNAEQuadraticCliqueFiveClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 7600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev C := encPair Ns Ns
private abbrev V := encPair I (encPair I I)
private abbrev M := encPair C V

theorem lookup_poly : ComputableInPolyTime (fun q : List Coupling × Key => lookupWeight q.1 q.2.1 q.2.2)
    (encPair Ws K) I := by
  let D := encPair Ws K
  let key := edge_poly.comp (fst D W).snd'
  let matchesKey := beq (snd D W).fst' key
  let found := findWithInput (test := fun (q : List Coupling × Key) r => r.1 == edge q.2.1 q.2.2)
    (fst Ws K) matchesKey
  have answer := optionElimWithInput (body := fun (_ : List Coupling × Key) (r : Coupling) => r.2)
    found (const 0) (snd D W).snd'
  exact answer.of_enc_eq (fun q => by unfold lookupWeight; cases q.1.find? _ <;> rfl)

theorem twins_poly : ComputableInPolyTime (fun q : (List Coupling × List Nat) × Key =>
    twins q.1.1 q.1.2 q.2.1 q.2.2) (encPair (encPair Ws Ns) K) B := by
  let D := encPair (encPair Ws Ns) K
  let q := fst D N
  let x := snd D N
  let es := q.fst'.fst'
  let u := q.snd'.fst'
  let v := q.snd'.snd'
  let wu := lookup_poly.comp (es.prod (u.prod x))
  let wv := lookup_poly.comp (es.prod (v.prod x))
  let body := bool_or' (bool_or' (beq x u) (beq x v)) (beq wu wv)
  exact allWithInput (test := fun (q : (List Coupling × List Nat) × Key) x =>
    (x == q.2.1) || (x == q.2.2) || (lookupWeight q.1.1 q.2.1 x == lookupWeight q.1.1 q.2.2 x))
    (fst (encPair Ws Ns) K).snd' body

private theorem split_poly : ComputableInPolyTime (fun q : List Coupling × List Nat => split q.1 q.2)
    (encPair Ws Ns) C := by
  let D := encPair Ws Ns
  let q := fst D N
  let ns := q.snd'
  let seed := listHeadDWithInput ns (const 0)
  let test := twins_poly.comp (q.prod (seed.prod (snd D N)))
  have inside := filterWithInput (test := fun (q : List Coupling × List Nat) v => twins q.1 q.2 (q.2.headD 0) v)
    (snd Ws Ns) test
  have outside := filterWithInput (test := fun (q : List Coupling × List Nat) v => !twins q.1 q.2 (q.2.headD 0) v)
    (snd Ws Ns) (bool_not.comp test)
  exact inside.prod outside

theorem within_poly : ComputableInPolyTime (fun q : List Coupling × List Nat => within q.1 q.2)
    (encPair Ws Ns) I := by
  let ns := snd Ws Ns
  let first := listHeadDWithInput ns (const 0)
  let second := listHeadDWithInput ((listTail N).comp ns) (const 0)
  exact lookup_poly.comp ((fst Ws Ns).prod (first.prod second))

private theorem discover_poly : ComputableInPolyTime discover Ws M := by
  let classes := split_poly.comp ((id' (encIn := Ws)).prod live_poly)
  let es := fst Ws C
  let cs := snd Ws C
  let left := cs.fst'
  let right := cs.snd'
  let ab := lookup_poly.comp (es.prod ((listHeadDWithInput left (const 0)).prod (listHeadDWithInput right (const 0))))
  let aa := within_poly.comp (es.prod left)
  let bb := within_poly.comp (es.prod right)
  exact (cs.prod (aa.prod (bb.prod ab))).comp ((id' (encIn := Ws)).prod classes)

theorem crossing_poly : ComputableInPolyTime (fun q : Classes × Int => crossing q.1.1 q.1.2 q.2)
    (encPair C I) Ws := by
  let D := encPair C I
  let H := encPair D N
  let data := (fst H N).fst'
  let x := (fst H N).snd'
  let y := snd H N
  let edgeTime := edge_poly.comp (x.prod y)
  have row := mapWithInput (f := fun (q : (Classes × Int) × Nat) y => uniformRow q.1.2 (q.2,y))
    ((fst D N).fst'.snd') (edgeTime.prod data.snd')
  exact flatMapWithInput (f := fun (q : Classes × Int) x => q.1.2.map (fun y => uniformRow q.2 (x,y)))
    (fst C I).fst' row

private theorem rows_poly : ComputableInPolyTime rows M Ws := by
  let cs := fst C V
  let ws := snd C V
  let aa := uniform_poly.comp (cs.fst'.prod ws.fst')
  let bb := uniform_poly.comp (cs.snd'.prod ws.snd'.fst')
  let ab := crossing_poly.comp (cs.prod ws.snd'.snd')
  exact listAppend' (listAppend' aa bb) ab

private theorem template_fits_poly : ComputableInPolyTime (fun q : List Coupling × Model => templateFits q.1 q.2)
    (encPair Ws M) B := by
  let keep := filterWithInput (test := fun (_ : Model) (w : Coupling) => w.2 != 0) rows_poly
    (bool_not.comp (beq (snd M W).snd' (const 0)))
  let src := fst Ws M
  let pat := keep.comp (snd Ws M)
  let count := length_list_binary W
  let hits := contains (pat.comp (fst (encPair Ws M) W)) (snd (encPair Ws M) W)
  have every := allWithInput (test := fun (q : List Coupling × Model) r => (template q.2).contains r) src hits
  exact bool_and' (beq (count.comp src) (count.comp pat)) every

private theorem score_poly : ComputableInPolyTime (fun q : Model × (Nat × Nat) => score q.1 q.2.1 q.2.2)
    (encPair M K) I := by
  let m := fst M K
  let k := snd M K
  let left := intBin_natCast.comp ((length_list_binary N).comp m.fst'.fst')
  let right := intBin_natCast.comp ((length_list_binary N).comp m.fst'.snd')
  let a := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp k.fst')) left
  let b := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp k.snd')) right
  let w := m.snd'
  let aa := intBin_mul' w.fst' (intBin_sub' (intBin_mul' a a) left)
  let bb := intBin_mul' w.snd'.fst' (intBin_sub' (intBin_mul' b b) right)
  let ab := intBin_mul' (intBin_mul' (intBin_mul' (const 2) w.snd'.snd') a) b
  exact intBin_add' (intBin_add' aa bb) ab

attribute [local irreducible] score in
theorem accepts_poly : ComputableInPolyTime (fun q : Model × Int => accepts q.1 q.2) (encPair M I) B := by
  let D := encPair M I
  let H := encPair D N
  let data := (fst H N).fst'
  let i := (fst H N).snd'
  let j := snd H N
  let cost := score_poly.comp (data.fst'.prod (i.prod j))
  let target := intBin_mul' (const 2) data.snd'
  let span := fun {A : Type} {enc : A ↪ List Bool} {f : A → List Nat}
      (names : ComputableInPolyTime f enc Ns) => show
      ComputableInPolyTime (fun x => List.range ((f x).length+1)) enc Ns from
    (unary_to_binary.map.comp (unary_range' (unary_add' ((length_list N).comp names) (const 1)))).of_enc_eq
      (fun _ => by simp)
  have inner := anyWithInput (test := fun (q : (Model × Int) × Nat) j => decide (score q.1.1 q.2 j ≤ 2*q.1.2))
    (span (fst D N).fst'.fst'.snd') (intBin_le' cost target)
  exact anyWithInput (test := fun (q : Model × Int) i =>
    (List.range (q.1.1.2.length+1)).any fun j => decide (score q.1 i j ≤ 2*q.2))
    (span (fst M I).fst'.fst') inner

attribute [local irreducible] templateFits accepts Budget.normalize discover in
theorem fast_poly : ComputableInPolyTime fast E O := by
  let src := fst E M
  let m := snd E M
  let fitsTime := template_fits_poly.comp (src.snd'.prod m)
  let verdict := accepts_poly.comp (m.prod src.fst')
  let decideIfFit := fitsTime.ite ((optionSome B).comp verdict) (const none)
  exact (decideIfFit.comp ((id' (encIn := E)).prod (discover_poly.comp (snd I Ws)))).comp Recover.normalize_poly

attribute [local irreducible] fast Recover.FiveBoundary.Closure.run in
theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) (encPair U E) O :=
  Recover.FourBoundary.or_else_poly (fast_poly.comp (snd U E)) Recover.FiveBoundary.Closure.run_poly

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms accepts_poly
#print axioms fast_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses
