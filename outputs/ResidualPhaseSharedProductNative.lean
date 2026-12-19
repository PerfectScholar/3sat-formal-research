import ResidualPhaseSharedProductDecision
import ResidualPhaseMixedNative

namespace CanonicalResidual.ProjectionWidth.SharedProduct

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open AffineCertificate (assumptions_poly)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair encCNF F
private abbrev T := encPair encCNF R
private abbrev K := encPair F R
private abbrev Answer := encOption encBool

set_option maxHeartbeats 950000

private theorem shared_poly : ComputableInPolyTime shared F encCNF :=
  filterWithInput (test := fun (q : Phases) r => q.2.contains r) (fst encCNF encCNF)
    (contains (fst F R).snd' (snd F R))

private theorem separate_poly : ComputableInPolyTime separate F F := by
  have left := filterWithInput (test := fun (q : Phases) r => !q.2.contains r)
    (fst encCNF encCNF) (bool_not.comp (contains (fst F R).snd' (snd F R)))
  have right := filterWithInput (test := fun (q : Phases) r => !q.1.contains r)
    (snd encCNF encCNF) (bool_not.comp (contains (fst F R).fst' (snd F R)))
  exact left.prod right

theorem products_poly : ComputableInPolyTime products F encCNF := by
  let r := (fst K R).snd'
  let s := snd K R
  have row := (AutarkyProfile.dedup_poly L).comp (listAppend' r s)
  have pairs := mapWithInput (f := fun (q : Phases × Clause Nat) s => (q.2 ++ s).dedup)
    (fst F R).snd' row
  exact flatMapWithInput (f := fun (q : Phases) r => q.2.map fun s => (r ++ s).dedup)
    (fst encCNF encCNF) pairs

private theorem partition_poly :
    ComputableInPolyTime (fun q : Phases => partition q.1 q.2) F D := by
  let c := fst encCNF encCNF
  let ps := snd encCNF encCNF
  let length := length_list L
  have small := (filter (unary_le' length (const 2))).comp ps
  have triple := (filter (beq length (const 3))).comp ps
  have large := (filter (unary_lt' (const 3) length)).comp ps
  exact (listAppend' c small).prod (triple.prod large)

theorem prepare_poly : ComputableInPolyTime prepare F D :=
  partition_poly.comp (shared_poly.prod (products_poly.comp separate_poly))

private theorem short_poly : ComputableInPolyTime short D encCNF :=
  listAppend' (fst encCNF F) (snd encCNF F).fst'

private theorem binary_poly : ComputableInPolyTime binary encCNF encBool :=
  computableInPolyTime_all_length_le 2

private theorem removeLiteral_poly :
    ComputableInPolyTime (fun q : Clause Nat × Literal Nat => removeLiteral q.1 q.2) (encPair R L) R := by
  let gate := encPair R L
  exact filterWithInput (test := fun (q : Clause Nat × Literal Nat) l => l != q.2)
    (fst R L) (bool_not.comp (beq (snd gate L) (fst gate L).snd'))

private theorem cut_poly :
    ComputableInPolyTime (fun q : (CNF Nat × Clause Nat) × Literal Nat => cut q.1.1 q.1.2 q.2)
      (encPair T L) encBool := by
  let t := fst T L
  let l := snd T L
  have pins := cons' (cons' l (const [])) (const [])
  have context := listAppend' t.fst' pins
  have rhs := removeLiteral_poly.comp (t.snd'.prod l)
  exact JointPivot.implies_poly.comp (context.prod (cons' rhs (const [])))

private theorem shorten_poly :
    ComputableInPolyTime (fun q : CNF Nat × Clause Nat => shorten q.1 q.2) T encCNF := by
  let c := fst encCNF R
  let r := snd encCNF R
  have implied := JointPivot.implies_poly.comp (c.prod (cons' r (const [])))
  have chosen := findWithInput (test := fun (q : CNF Nat × Clause Nat) l => cut q.1 q.2 l) r cut_poly
  have trimmed := optionMapWithInput (f := fun (q : CNF Nat × Clause Nat) l => removeLiteral q.2 l) chosen
    (removeLiteral_poly.comp ((fst T L).snd'.prod (snd T L)))
  have keep := cons' (optionGetDWithInput trimmed r) (const [])
  exact implied.ite (const []) keep

private theorem refineRows_poly :
    ComputableInPolyTime (fun p : Phases => refineRows p.1 p.2) F encCNF :=
  flatMapWithInput (f := fun (p : Phases) r => shorten p.1 r) (snd encCNF encCNF)
    (shorten_poly.comp ((fst F R).fst'.prod (snd F R)))

private theorem pinned_poly :
    ComputableInPolyTime pinned K encCNF :=
  listAppend' (fst F R).fst' (assumptions_poly.comp (snd F R))

theorem query_poly : ComputableInPolyTime query K encCNF := by
  have join : ComputableInPolyTime (fun p : Phases => p.1 ++ refineRows p.1 p.2) F encCNF :=
    listAppend' (fst encCNF encCNF) refineRows_poly
  exact (join.comp (pinned_poly.prod (fst F R).snd')).of_enc_eq (fun _ => rfl)

private theorem decideBinary_poly : ComputableInPolyTime decideBinary encCNF Answer :=
  binary_poly.ite ((optionSome encBool).comp (bool_not.comp TwoSAT.computableInPolyTime_solve)) (const none)

theorem probe_poly : ComputableInPolyTime probe K Answer := by
  have immediate := JointPivot.implies_poly.comp ((fst F R).fst'.prod (cons' (snd F R) (const [])))
  exact immediate.ite (const (some true)) (decideBinary_poly.comp query_poly)

private theorem results_poly : ComputableInPolyTime results D (encList Answer) := by
  let d := fst D R
  let r := snd D R
  exact mapWithInput (f := fun (d : Prepared) r => probe ((d.1,d.2.1),r)) (snd encCNF F).snd'
    (probe_poly.comp ((d.fst'.prod d.snd'.fst').prod r))

private theorem decideResults_poly : ComputableInPolyTime decideResults (encList Answer) Answer :=
  (contains id' (const (some false))).ite (const (some false))
    ((contains id' (const (none : Option Bool))).ite (const none) (const (some true)))

theorem decidePrepared_poly : ComputableInPolyTime decidePrepared D Answer :=
  decideResults_poly.comp results_poly

private theorem phasesBinary_poly : ComputableInPolyTime Mixed.binary F encBool :=
  bool_and' (binary_poly.comp (fst encCNF encCNF)) (binary_poly.comp (snd encCNF encCNF))

theorem recognize_poly : ComputableInPolyTime recognize F Answer :=
  phasesBinary_poly.ite (decidePrepared_poly.comp (prepare_poly.comp Implicate.pair_poly)) (const none)

private theorem output_poly : ComputableInPolyTime output D (encOption encCNF) :=
  (beq decidePrepared_poly (const (some true))).ite ((optionSome encCNF).comp short_poly) (const none)

theorem summarize_poly : ComputableInPolyTime summarize F (encOption encCNF) :=
  phasesBinary_poly.ite (output_poly.comp (prepare_poly.comp Implicate.pair_poly)) (const none)

end CanonicalResidual.ProjectionWidth.SharedProduct

#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.prepare_poly
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.probe_poly
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.summarize_poly
