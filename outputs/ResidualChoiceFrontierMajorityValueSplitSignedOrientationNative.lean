import ResidualChoiceFrontierMajorityValueSplitSignedOrientationEvidence
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 950000

private abbrev N := encList encNat
private abbrev S := encList N
private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev C := encPair encNat (encPair encBool encTriple)
private abbrev CS := encList C
private abbrev P := encPair C C
private abbrev PS := encList P
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem row_poly : ComputableInPolyTime (fun p : Triple × Bool => row p.1 p.2)
    (encPair encTriple encBool) encTriple := by
  let t := fst encTriple encBool
  let flip := t.fst'.prod (t.snd'.snd'.prod t.snd'.fst')
  exact (snd encTriple encBool).ite flip t

def reorderWith (query : Form × List Nat) : Form :=
  query.1.map fun t => row t (query.2.contains t.1 == query.2.contains t.2.1)

theorem reorderWith_eq (f : Form) (on : List Nat) : reorderWith (f,on) = orient f (findOrder f on.contains) := by
  unfold reorderWith orient
  conv_lhs => rw [← List.zipIdx_map_fst 0 f,List.map_map]
  apply List.map_congr_left
  rintro ⟨t,i⟩ seen
  have same : f.getD i (0,0,0) = t := by
    rw [List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp seen]
    rfl
  change row t _ = row t (findOrder f on.contains i)
  rw [findOrder,same]

theorem reorderWith_lifts {f : Form} {on : List Nat} (yes : Source f on.contains) :
    Lifts (reorderWith (f,on)) on.contains := by
  rw [reorderWith_eq]
  exact findOrder_lifts yes

theorem reorderWith_poly : ComputableInPolyTime reorderWith (encPair encForm N) encForm := by
  let Q := encPair encForm N
  let truth := (fst Q encTriple).snd'
  let t := snd Q encTriple
  have compareBits := beq (contains truth t.fst') (contains truth t.snd'.fst')
  exact mapWithInput (f := fun (p : Form × List Nat) t => row t (p.2.contains t.1 == p.2.contains t.2.1))
    (fst encForm N) (row_poly.comp (t.prod compareBits))

private theorem row_alternatives_poly : ComputableInPolyTime (fun p : Triple × Nat =>
    [(p.2,false,row p.1 false),(p.2,true,row p.1 true)]) (encPair encTriple encUnary) CS := by
  let t := fst encTriple encUnary
  let i := unary_to_binary.comp (snd encTriple encUnary)
  have start := i.prod ((const (encOut := encBool) false).prod t)
  have flip := t.fst'.prod (t.snd'.snd'.prod t.snd'.fst')
  have other := i.prod ((const (encOut := encBool) true).prod flip)
  exact cons' start (cons' other (const ([] : List Choice)))

theorem alternatives_poly : ComputableInPolyTime alternatives encForm CS :=
  flatMapWithInput (f := fun (_ : Form) (p : Triple × Nat) =>
    [(p.2,false,row p.1 false),(p.2,true,row p.1 true)])
    (zipIdx encTriple) (row_alternatives_poly.comp (snd encForm (encPair encTriple encUnary)))

theorem pairs_poly : ComputableInPolyTime pairs encForm PS := by
  let head := (fst (encPair CS C) C).snd'
  let tail := snd (encPair CS C) C
  have inside := mapWithInput (f := fun (p : List Choice × Choice) q => (p.2,q))
    (fst CS C) (head.prod tail)
  let grid := flatMapWithInput (f := fun (cs : List Choice) p => cs.map fun q => (p,q))
    (id' (encIn := CS)) inside
  exact grid.comp alternatives_poly

private theorem rowRequests_poly : ComputableInPolyTime rowRequests encTriple ES := by
  have pin := cons' (id' (encIn := encTriple)) (const ([] : Form))
  exact (requests_poly.comp pin).of_enc_eq (fun _ => by simp [requests])

private theorem compare_poly :
    ComputableInPolyTime (fun p : List Nat × PairOfChoices => compare p.1 p.2.1 p.2.2)
      (encPair N P) encBool := by
  let Q := encPair N P
  let Outer := encPair Q E
  let outer := fst Outer E
  let y := snd Outer E
  let x := outer.snd'
  let visit := outer.fst'.fst'
  have diff := ComputableInPolyTime.bne (contains visit x.snd') (contains visit y.snd')
  have report := bool_and' (beq x.fst' y.fst') diff
  let selectRow := (fst Q E).snd'.snd'.snd'.snd'
  have inside := anyWithInput (test := fun (p : (List Nat × PairOfChoices) × (Nat × Nat)) (y : Nat × Nat) =>
      (p.2.1 == y.1) && (p.1.1.contains p.2.2 != p.1.1.contains y.2))
    (rowRequests_poly.comp selectRow) report
  let firstRow := (snd N P).fst'.snd'.snd'
  exact anyWithInput (test := fun (p : List Nat × PairOfChoices) (x : Nat × Nat) =>
    (rowRequests p.2.2.2.2).any fun y => (x.1 == y.1) && (p.1.contains x.2 != p.1.contains y.2))
    (rowRequests_poly.comp firstRow) inside

private theorem excludes_poly :
    ComputableInPolyTime (fun q : Samples × PairOfChoices => excludes q.1 q.2.1 q.2.2) (encPair S P) encBool := by
  let Q := encPair S P
  let h := fst Q N
  let b := snd Q N
  have raw := compare_poly.comp (b.prod h.snd')
  have step : ComputableInPolyTime (fun p : (Samples × PairOfChoices) × List Nat =>
      compare p.2 p.1.2.1 p.1.2.2) (encPair Q N) encBool := raw.of_enc_eq (fun _ => rfl)
  exact anyWithInput (test := fun (q : Samples × PairOfChoices) (b : List Nat) => compare b q.2.1 q.2.2)
    (fst S P) step

private theorem forbid_poly : ComputableInPolyTime (fun q : PairOfChoices => forbid q.1 q.2) P R := by
  let p := fst C C
  let q := snd C C
  let one := p.fst'.prod (bool_not.comp p.snd'.fst')
  let two := q.fst'.prod (bool_not.comp q.snd'.fst')
  exact cons' one (cons' two (const ([] : Clause Nat)))

private abbrev Q := encPair encForm S

theorem compile_poly : ComputableInPolyTime (fun q : Form × Samples => compile q.1 q.2) Q encCNF := by
  let input := fst Q P
  let p := snd Q P
  have advance := excludes_poly.comp (input.snd'.prod p)
  have keep := filterWithInput (test := fun (q : Form × Samples) (p : PairOfChoices) => excludes q.2 p.1 p.2)
    (pairs_poly.comp (fst encForm S)) advance
  exact (map forbid_poly).comp keep

private theorem sourceCheck_poly :
    ComputableInPolyTime (fun p : Form × List Nat => sourceCheck p.1 p.2.contains) (encPair encForm N) encBool := by
  let G := encPair encForm N
  let on := (fst G encTriple).snd'
  let t := snd G encTriple
  let x := contains on t.fst'
  let y := contains on t.snd'.fst'
  let z := contains on t.snd'.snd'
  exact allWithInput (test := fun (p : Form × List Nat) t =>
    (p.2.contains t.1 == p.2.contains t.2.1) || (p.2.contains t.1 == p.2.contains t.2.2))
    (fst encForm N) (bool_or' (beq x y) (beq x z))

theorem check_poly : ComputableInPolyTime check Q encBool := by
  let h := fst Q N
  let b := snd Q N
  have raw := sourceCheck_poly.comp (h.fst'.prod b)
  have step : ComputableInPolyTime (fun p : (Form × Samples) × List Nat =>
      sourceCheck p.1.1 p.2.contains) (encPair Q N) encBool := raw.of_enc_eq (fun _ => rfl)
  have validates := allWithInput (test := fun (q : Form × Samples) (b : List Nat) => sourceCheck q.1 b.contains)
    (snd encForm S) step
  exact bool_and' validates (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp compile_poly))

theorem visible_poly : ComputableInPolyTime visible encForm N := by
  have step : ComputableInPolyTime (fun p : Nat × Nat => [p.1,p.2]) E N :=
    cons' (fst encNat encNat) (cons' (snd encNat encNat) (const ([] : List Nat)))
  let collect := flatMapWithInput (f := fun (_ : Requests) (p : Nat × Nat) => [p.1,p.2])
    (id' (encIn := ES)) (step.comp (snd ES E))
  exact collect.comp requests_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
