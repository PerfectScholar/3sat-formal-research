import ResidualPhaseChoice
import ResidualPhaseGateNative

/-! Binary-encoding cost of finding and recording model-preserving selections. -/
namespace CanonicalResidual.PhaseJoin.Choice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Bucket (Query encQuery)
open Gate (Binding Probe Ports encBinding encBindings encPorts encProbe)

private abbrev encRow := BatchBinary.encRow
private abbrev encWithRow := encPair encProbe encRow

private theorem allRows_poly : ComputableInPolyTime allRows encNetwork encCNF := by
  let read := snd encNetwork encFactor
  have tail : ComputableInPolyTime (fun p : Network × Factor => p.2.2.flatten)
      (encPair encNetwork encFactor) encCNF := (flatten encRow).comp read.snd'
  exact flatMapWithInput (f := fun (_ : Network) f => f.1 ++ f.2.flatten) id'
    (listAppend' read.fst' tail)

private theorem freeOf_poly (b : Bool) :
    ComputableInPolyTime (fun p : Nat × Clause Nat => freeOf p.1 b p.2) (encPair encNat encRow) encBool :=
  bool_not.comp (contains (snd encNat encRow) ((fst encNat encRow).prod (const (!b))))

private theorem guardHit_poly (x y : Bool) :
    ComputableInPolyTime (fun p : Probe × Clause Nat => guardHit p.1 x y p.2) encWithRow encBool := by
  let read := fst encProbe encRow
  let r := snd encProbe encRow
  exact bool_or' (contains r (read.snd'.fst'.prod (const x))) (contains r (read.snd'.snd'.prod (const y)))

set_option maxHeartbeats 900000 in
private theorem retains_poly (x y b : Bool) : ComputableInPolyTime (fun p => retains p x y b) encProbe encBool := by
  let p := fst encProbe encRow
  let r := snd encProbe encRow
  have free : ComputableInPolyTime (fun p : Probe × Clause Nat => freeOf p.1.1.2 b p.2)
      encWithRow encBool := (freeOf_poly b).comp' (p.fst'.snd'.prod r)
  exact allWithInput (test := fun (p : Probe) r => freeOf p.1.2 b r || guardHit p x y r)
    (allRows_poly.comp (fst encQuery encPorts).fst') (bool_or' free (guardHit_poly x y))

private theorem pureAt_poly (b : Bool) : ComputableInPolyTime (fun q => pureAt q b) encQuery encBool :=
  allWithInput (test := fun (q : Query) r => freeOf q.2 b r)
    (allRows_poly.comp (fst encNetwork encNat))
    ((freeOf_poly b).comp ((fst encQuery encRow).snd'.prod (snd encQuery encRow)))

private theorem safeAt_poly (x y b : Bool) : ComputableInPolyTime (fun p => safeAt p x y b) encProbe encBool :=
  bool_or' (Gate.blocked_poly x y (!b)) (retains_poly x y b)

private theorem covers_poly (x y : Bool) : ComputableInPolyTime (fun p => covers p x y) encProbe encBool :=
  bool_or' (safeAt_poly x y false) (safeAt_poly x y true)

theorem accepts_poly : ComputableInPolyTime accepts encProbe encBool := by
  let args := snd encQuery encPorts
  have earlier := bool_and' (binary_lt' args.fst' args.snd') (binary_lt' args.snd' (fst encQuery encPorts).snd')
  exact bool_and' earlier
    (bool_and' (bool_and' (covers_poly false false) (covers_poly false true))
      (bool_and' (covers_poly true false) (covers_poly true true)))

private theorem binding_poly : ComputableInPolyTime binding encProbe encBinding :=
  (fst encQuery encPorts).snd'.prod ((snd encQuery encPorts).prod
    (((bool_not.comp (safeAt_poly false false false)).prod (bool_not.comp (safeAt_poly false true false))).prod
      ((bool_not.comp (safeAt_poly true false false)).prod (bool_not.comp (safeAt_poly true true false)))))

private theorem choose_poly : ComputableInPolyTime choose encQuery (encOption encPorts) :=
  findWithInput (test := fun (q : Query) p => accepts (q,p))
    (Gate.pairs_poly.comp (Bucket.names_poly.comp (fst encNetwork encNat))) accepts_poly

private theorem offer_poly : ComputableInPolyTime offer encQuery encBindings := by
  have useConstant (b : Bool) : ComputableInPolyTime (fun q : Query => [constant q.2 b]) encQuery encBindings :=
    cons' ((snd encNetwork encNat).prod (const ((0,0),Gate.rows fun _ _ => b))) (const [])
  have guarded := optionElimWithInput (body := fun q p => [binding (q,p)]) choose_poly (const [])
    (cons' binding_poly (const []))
  exact (pureAt_poly false).ite (useConstant false) ((pureAt_poly true).ite (useConstant true) guarded)

theorem discover_poly : ComputableInPolyTime discover encNetwork encBindings :=
  flatMapWithInput (f := fun (net : Network) v => offer (net,v)) Gate.orderedNames_poly offer_poly

theorem discover_size_input (net : Network) : (encBindings (discover net)).length ≤ 35*(encNetwork net).length := by
  have per (v : Nat) : (encBindings (offer (net,v))).length ≤ 35*(encList encNat [v]).length := by
    rcases offer_shape (net,v) with empty | ⟨g,one,target,cert⟩
    · simp [empty,encBindings]
    · change g.1 = v at target
      rw [one,← target]
      exact Gate.singleton_size g cert.left_le cert.right_le
  exact (Gate.ordered_scan_size net _ per).trans (Nat.mul_le_mul_left _ (Gate.names_size_input net))

end CanonicalResidual.PhaseJoin.Choice

#print axioms CanonicalResidual.PhaseJoin.Choice.discover_poly
#print axioms CanonicalResidual.PhaseJoin.Choice.discover_size_input
