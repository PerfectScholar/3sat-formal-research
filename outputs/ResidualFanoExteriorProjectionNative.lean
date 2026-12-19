import ResidualFanoExteriorProjection
import ResidualFanoPairIndexNative

namespace CanonicalResidual.NAE.FanoIndex.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev NN := encList N
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev I := encList (encPair (encPair N N) N)
private abbrev Q := encPair C S
private abbrev P := encPair S NN

theorem inside_poly : ComputableInPolyTime inside S NN := by
  let first := fst T (encPair N T)
  let last := (snd T (encPair N T)).fst'
  exact cons' first.fst' (cons' first.snd'.fst' (cons' first.snd'.snd' (cons' last (const []))))

theorem ports_poly : ComputableInPolyTime ports S NN := by
  let p := (snd T (encPair N T)).snd'
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd' (const [])))

theorem triangles_poly : ComputableInPolyTime triangles S (encList T) := by
  let left := fst T (encPair N T)
  let right := snd T (encPair N T)
  let a := left.fst'
  let b := left.snd'.fst'
  let c := left.snd'.snd'
  let d := right.fst'
  let u := right.snd'.fst'
  let v := right.snd'.snd'.fst'
  let w := right.snd'.snd'.snd'
  exact cons' (u.prod (a.prod b)) (cons' (u.prod (c.prod d)) (cons' (v.prod (a.prod c))
    (cons' (v.prod (b.prod d)) (cons' (w.prod (a.prod d)) (cons' (w.prod (b.prod c)) (const []))))))

private theorem row_poly : ComputableInPolyTime row T NN := by
  let pair := snd N (encPair N N)
  exact cons' (fst N (encPair N N)) (cons' pair.fst' (cons' pair.snd' (const [])))

theorem equations_poly : ComputableInPolyTime equations S C := by
  let p := (snd T (encPair N T)).snd'
  let u := p.fst'
  let v := p.snd'.fst'
  let w := p.snd'.snd'
  let clause (name : Site → Nat) (cost : ComputableInPolyTime name S N) (b : Bool) :
      ComputableInPolyTime (fun s => [((ports s).getD 0 0,!b),(name s,b)]) S R :=
    cons' (u.prod (const !b)) (cons' (cost.prod (const b)) (const []))
  exact cons' (clause _ v true) (cons' (clause _ v false)
    (cons' (clause _ w true) (cons' (clause _ w false) (const []))))

theorem packet_poly : ComputableInPolyTime packet S C :=
  (encodeRows_poly.comp ((map row_poly).comp triangles_poly)).of_enc_eq
    (fun s => congrArg (fun rows => C (encodeRows rows)) (ordered_rows s).symm)

theorem boundary_poly : ComputableInPolyTime boundary P C := by
  let hiddenList := (fst P T).snd'
  let t := snd P T
  have yes : ComputableInPolyTime
      (fun p : (Site × List Nat) × Triple => !(p.1.2.contains p.2.2.1 || p.1.2.contains p.2.2.2))
      (encPair P T) B :=
    bool_not.comp (bool_or' (contains hiddenList t.snd'.fst') (contains hiddenList t.snd'.snd'))
  have reduced : ComputableInPolyTime (fun q : Site × List Nat =>
      (triangles q.1).filter fun (t : Triple) => !(q.2.contains t.2.1 || q.2.contains t.2.2)) P (encList T) :=
    filterWithInput (test := fun (q : Site × List Nat) (t : Triple) => !(q.2.contains t.2.1 || q.2.contains t.2.2))
      (triangles_poly.comp (fst S NN)) yes
  exact listAppend' (equations_poly.comp (fst S NN)) (encodeRows_poly.comp ((map row_poly).comp reduced))

private theorem subset_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains) (encPair R R) B := by
  let H := encPair R R
  exact allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l) (fst R R)
    (contains (encA := L) (fst H L).snd' (snd H L))

theorem matchRow_poly : ComputableInPolyTime matchRow (encPair R R) B :=
  bool_and' subset_poly (subset_poly.comp ((snd R R).prod (fst R R)))

theorem hasRow_poly : ComputableInPolyTime hasRow (encPair C R) B := by
  let D := encPair C R
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => matchRow (r,p.2)) (fst C R)
    (matchRow_poly.comp ((snd D R).prod (fst D R).snd'))

theorem rest_poly : ComputableInPolyTime rest Q C := by
  let table := packet_poly.comp (fst Q R).snd'
  exact filterWithInput (test := fun (q : CNF Nat × Site) r => !hasRow (packet q.2,r)) (fst C S)
    (bool_not.comp (hasRow_poly.comp (table.prod (snd Q R))))

theorem hiddenBy_poly : ComputableInPolyTime hiddenBy Q NN := by
  let state := fst Q N
  let x := snd Q N
  let tests := bool_and' (bool_not.comp (contains (ports_poly.comp state.snd') x))
    (bool_not.comp (contains ((CNF.computableInPolyTime_vars N).comp state.fst') x))
  exact filterWithInput (test := fun (q : CNF Nat × Site) x => !(ports q.2).contains x && !q.1.vars.contains x)
    (inside_poly.comp (snd C S)) tests

theorem whole_poly : ComputableInPolyTime whole Q B :=
  allWithInput (test := fun (q : CNF Nat × Site) r => hasRow (q.1,r)) (packet_poly.comp (snd C S))
    (hasRow_poly.comp ((fst Q R).fst'.prod (snd Q R)))

theorem replace_poly : ComputableInPolyTime replace Q C := by
  let addBoundary := boundary_poly.comp ((snd C S).prod hiddenBy_poly)
  exact (listAppend' (fst C S) addBoundary).comp (rest_poly.prod (snd C S))

theorem eligible_poly : ComputableInPolyTime eligible Q B := by
  have localNames : ComputableInPolyTime hidden Q NN := hiddenBy_poly.comp (rest_poly.prod (snd C S))
  exact bool_and' whole_poly (bool_not.comp ((listIsEmpty' N).comp localNames))

theorem select_poly : ComputableInPolyTime select C (encOption S) :=
  findWithInput (test := fun f s => eligible (f,s)) ((snd I SS).comp analyze_poly) eligible_poly

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun f s => replace (f,s)) select_poly id' replace_poly

def solve (f : CNF Nat) : Option Bool := FanoIndex.solve (step f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (FanoIndex.solve_exact hit).trans (step_sat f)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := FanoIndex.solve_poly.comp step_poly

end CanonicalResidual.NAE.FanoIndex.Projection
