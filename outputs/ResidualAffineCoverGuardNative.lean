import ResidualAffineCoverGuard
import ResidualAffineCoverClosureNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials)

set_option maxRecDepth 13000
set_option maxHeartbeats 450000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair G G
private abbrev A := encPair Q G
private abbrev O := encOption encBool

theorem pairs_poly : ComputableInPolyTime pairs D (encList P) := by
  let outer := fst (encPair D G) G
  let inner := mapWithInput (f := fun (p : Denials × Equations) d => (p.2,d)) (fst D G)
    (outer.snd'.prod (snd (encPair D G) G))
  let all := mapWithInput (f := fun (ds : Denials) d => ds.map fun e => (d,e)) id' inner
  exact ((flatten P).comp all).of_enc_eq (fun ds => by simp [pairs,List.flatMap_def])

theorem guard_poly :
    ComputableInPolyTime (fun p : Equations × Pair => guard p.1 p.2) (encPair G P) G := by
  let pair := snd G P
  let ds := cons' pair.fst' (cons' pair.snd' (const []))
  exact AffineCoverEnvelope.envelope_poly.comp ((fst G P).prod ds)

theorem impossible_poly :
    ComputableInPolyTime (fun p : Query × Equations => impossible p.1 p.2) A encBool := by
  let q := fst Q G
  let restricted := (listAppend' (snd Q G) q.fst').prod q.snd'
  let board := (fst G D).comp (AffineCoverClosure.close_poly.comp restricted)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp board)

theorem exclude_poly :
    ComputableInPolyTime (fun p : Query × Equations => exclude p.1 p.2) A G := by
  let q := fst Q G
  let neg := AffineCoverEnvelope.blockNeg_poly.comp (q.fst'.prod (snd Q G))
  let empty := (listIsEmpty' encEqn).comp neg
  exact empty.ite (const []) (impossible_poly.ite neg (const []))

attribute [local irreducible] guard exclude in
theorem offer_poly :
    ComputableInPolyTime (fun p : Query × Pair => offer p.1 p.2) (encPair Q P) G := by
  let q := fst Q P
  let g : ComputableInPolyTime (fun p : Query × Pair => guard p.1.1 p.2) (encPair Q P) G :=
    guard_poly.comp (q.fst'.prod (snd Q P))
  let trial := exclude_poly.comp (q.prod g)
  exact trial.of_enc_eq (fun _ => rfl)

theorem learn_poly : ComputableInPolyTime learn Q G := by
  let all := mapWithInput (f := offer) (pairs_poly.comp (snd G D)) offer_poly
  exact ((flatten encEqn).comp all).of_enc_eq (fun ds => by
    simp only [learn,List.flatMap_def,Function.comp_apply]
    rfl)

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (listAppend' learn_poly (fst G D)).prod (snd G D)

theorem finish_poly : ComputableInPolyTime finish Q O := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G D)
  let empty := (listIsEmpty' G).comp (snd G D)
  exact live.ite (empty.ite (const (some true)) AffineCoverClosure.run_poly) (const (some false))

theorem improve_poly : ComputableInPolyTime improve Q O :=
  finish_poly.comp (AffineCoverClosure.close_poly.comp strengthen_poly)

theorem run_poly : ComputableInPolyTime run Q O := by
  let runWithFallback := optionElimWithInput (body := fun (_ : Query) out => some out)
    AffineCoverClosure.run_poly improve_poly ((optionSome encBool).comp (snd Q encBool))
  exact runWithFallback.of_enc_eq (fun q => by
    cases hit : AffineCoverClosure.run q <;> simp [run,hit])

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O := by
  let compiled := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_poly
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (run_poly.comp ((const []).prod compiled)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverGuard
