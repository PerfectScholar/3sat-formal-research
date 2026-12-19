import ResidualFanoRectangleDecision

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2550000
set_option maxRecDepth 7500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev C := encCNF
private abbrev B := encBool
private abbrev NN := encList N
private abbrev RR := encList NN
private abbrev R := BatchBinary.encRow
private abbrev K := encPair N N
private abbrev O := encPair K K
private abbrev T := encPair N K
private abbrev S := encPair T (encPair N T)
private abbrev D := encPair T N
private abbrev E := encPair K N
private abbrev I := encList E
private abbrev P := encPair NN (encPair NN NN)
private abbrev A := encPair D P
private abbrev X := encPair C D
private abbrev J := encPair I O
private abbrev L := encPair N P

private theorem firstEdges_poly : ComputableInPolyTime firstEdges D O :=
  let abc := fst T N
  (abc.fst'.prod abc.snd'.fst').prod (abc.snd'.snd'.prod (snd T N))

private theorem secondEdges_poly : ComputableInPolyTime secondEdges D O :=
  let abc := fst T N
  (abc.fst'.prod abc.snd'.snd').prod (abc.snd'.fst'.prod (snd T N))

private theorem thirdEdges_poly : ComputableInPolyTime thirdEdges D O :=
  let abc := fst T N
  (abc.fst'.prod (snd T N)).prod (abc.snd'.fst'.prod abc.snd'.snd')

private theorem pairRows_poly : ComputableInPolyTime pairRows (encPair N O) C := by
  let x := fst N O
  let edges := snd N O
  let l := cons' x (cons' edges.fst'.fst' (cons' edges.fst'.snd' (const [])))
  let r := cons' x (cons' edges.snd'.fst' (cons' edges.snd'.snd' (const [])))
  exact NAE.encodeRows_poly.comp (cons' l (cons' r (const [])))

private theorem column_poly : ComputableInPolyTime column (encPair O NN) C := by
  let Q := encPair O NN
  let body := pairRows_poly.comp ((snd Q N).prod (fst Q N).fst')
  exact flatMapWithInput (encB := R) (f := fun (q : Opposite × List Nat) p => pairRows (p,q.1))
    (snd O NN) body

theorem region_poly : ComputableInPolyTime region A C := by
  let k := fst D P
  let p := snd D P
  let u := column_poly.comp ((firstEdges_poly.comp k).prod p.fst')
  let v := column_poly.comp ((secondEdges_poly.comp k).prod p.snd'.fst')
  let w := column_poly.comp ((thirdEdges_poly.comp k).prod p.snd'.snd')
  exact listAppend' (listAppend' u v) w

theorem active_poly : ComputableInPolyTime active P B := by
  have empty : ComputableInPolyTime (List.isEmpty : List Nat → Bool) NN B :=
    (beq (length_list N) (const (encOut := encUnary) 0)).of_enc_eq (fun xs => by cases xs <;> rfl)
  let tail := snd NN (encPair NN NN)
  exact bool_not.comp (bool_or' (bool_or' (empty.comp (fst NN (encPair NN NN)))
    (empty.comp tail.fst')) (empty.comp tail.snd'))

private theorem root_poly : ComputableInPolyTime root P N := by
  exact ((listGetD (encA := N) 0).comp ((fst NN (encPair NN NN)).prod
    (const (encOut := encUnary) 0))).of_enc_eq (fun ⟨xs,_,_⟩ => by
      cases xs <;> rfl)

private theorem links_poly : ComputableInPolyTime links L C := by
  let p := snd N P
  let all := listAppend' (listAppend' p.fst' p.snd'.fst') p.snd'.snd'
  exact flatMapWithInput (encB := R) (f := fun (q : Nat × Ports) n => Overlap.link q.1 n) all
    (Overlap.link_poly.comp ((fst L N).fst'.prod (snd L N)))

theorem folded_poly : ComputableInPolyTime folded A C := by
  let k := fst D P
  let p := snd D P
  let x := root_poly.comp p
  let rep : ComputableInPolyTime (fun q : Bank => site q.1 (root q.2,root q.2,root q.2)) A S :=
    k.fst'.prod (k.snd'.prod (x.prod (x.prod x)))
  exact listAppend' (links_poly.comp (x.prod p)) (Projection.packet_poly.comp rep)

private theorem columnPorts_poly : ComputableInPolyTime columnPorts J NN := by
  let select := Overlap.completions_poly.comp ((fst I O).prod (snd I O).fst')
  let q := fst J N
  let yes := contains q.fst' (q.snd'.snd'.prod (snd J N))
  exact filterWithInput (test := fun (p : Index × Opposite) x => p.1.contains (p.2.2,x)) select yes

theorem findPorts_poly : ComputableInPolyTime findPorts (encPair I D) P := by
  let idx := fst I D
  let k := snd I D
  let u := columnPorts_poly.comp (idx.prod (firstEdges_poly.comp k))
  let v := columnPorts_poly.comp (idx.prod (secondEdges_poly.comp k))
  let w := columnPorts_poly.comp (idx.prod (thirdEdges_poly.comp k))
  exact u.prod (v.prod w)

theorem rawBank_poly : ComputableInPolyTime rawBank X A := by
  let idx := index_poly.comp (GlobalCut.recover_poly.comp (fst C D))
  exact (snd C D).prod (findPorts_poly.comp (idx.prod (snd C D)))

private theorem leftover_poly : ComputableInPolyTime leftover (encPair C C) C := by
  let f := fst C C
  let q := fst (encPair C C) R
  let r := snd (encPair C C) R
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !Projection.hasRow (p.2,r)) f
    (bool_not.comp (Projection.hasRow_poly.comp (q.snd'.prod r)))

theorem applyBank_poly : ComputableInPolyTime applyBank (encPair C A) C := by
  let bank := snd C A
  let activeBank := active_poly.comp bank.snd'
  let outer := leftover_poly.comp ((fst C A).prod (region_poly.comp bank))
  exact activeBank.ite (listAppend' outer (folded_poly.comp bank)) (fst C A)

theorem preprocess_poly : ComputableInPolyTime preprocess X C :=
  applyBank_poly.comp ((fst C D).prod rawBank_poly)

theorem solve_poly : ComputableInPolyTime solve X (encOption B) :=
  CommonPivot.tryCommon_poly.comp preprocess_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle
