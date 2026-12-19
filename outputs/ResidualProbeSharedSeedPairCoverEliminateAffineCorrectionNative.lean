import ResidualProbeSharedSeedPairCoverEliminateAffineCorrection
import ResidualProbeSharedSeedPairCoverEliminateGaugeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open AffineSharedElimination.Update (encBook encStage)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev Two := encPair B B
private abbrev Four := encPair Two Two
private abbrev Eight := encPair Four Four
private abbrev W := encPair B (encPair B B)
private abbrev Sign := encPair W B
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T
private abbrev A := encPair Ns B
private abbrev As := encList A

set_option maxRecDepth 23500
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime CoverEliminate.read
attribute [local irreducible] AffineSharedElimination.Update.accepts

private theorem equations_poly : ComputableInPolyTime equations Eight (encList Sign) :=
  ComputableInPolyTime.of_finite _

private theorem encode_poly :
    ComputableInPolyTime (fun p : Names × Marks => encode p.1 p.2) (encPair Ns Sign) E := by
  let mark := snd Ns Sign
  exact encAffineEquation_mk_polyTime N
    (Stabilizer.key_poly.comp ((fst Ns Sign).prod mark.fst')) mark.snd'

private theorem hull_poly : ComputableInPolyTime hull T G := by
  let marks := equations_poly.comp Stabilizer.truth_poly
  let row := encode_poly.comp ((fst T Sign).fst'.prod (snd T Sign))
  exact mapWithInput (f := fun (t : Table) e => encode t.1 e) marks row

private theorem register_poly : ComputableInPolyTime register N E :=
  encAffineEquation_mk_polyTime N (cons' id' (cons' id' (const []))) (const false)

theorem frame_poly : ComputableInPolyTime frame F G := by
  let reg := (map register_poly).comp names_poly
  let eqs := flatMapWithInput (f := fun (_ : Network) t => hull t) id' (hull_poly.comp (snd F T))
  unfold frame
  exact listAppend' reg eqs

theorem prepareFrame_poly : ComputableInPolyTime prepareFrame G encStage :=
  AffineSharedElimination.Update.install_poly.comp
    (AffineSharedElimination.Update.prepare_poly.prod (const (encOut := G) []))

private theorem conditions_poly :
    ComputableInPolyTime (fun p : Names × Names => conditions p.1 p.2) (encPair Ns Ns) G := by
  let d := encPair Ns Ns
  let x := snd d N
  let mode := (fst d N).snd'
  let eq := encAffineEquation_mk_polyTime N (cons' x (const [])) (contains mode x)
  exact mapWithInput (f := fun (p : Names × Names) v => (⟨[v],p.2.contains v⟩ : AffineEquation Nat))
    (fst Ns Ns) eq

private theorem live_poly :
    ComputableInPolyTime (fun p : Tape × Table => live p.1 p.2) (encPair encStage T) As := by
  let d := encPair encStage T
  let fields := fst d Ns
  let key := snd d Ns
  let scope := (snd encStage T).fst'
  let issued := conditions_poly.comp (fields.snd'.fst'.prod key)
  let check := AffineSharedElimination.Update.accepts_poly.comp (fields.fst'.prod issued)
  let keys := filterWithInput (test := fun (p : Tape × Table) key =>
      AffineSharedElimination.Update.accepts p.1 (conditions p.2.1 key))
    ((Pendant.alternatives_poly 3).comp scope) check
  let cost := read_poly.comp (key.prod fields.snd')
  unfold live
  refine (mapWithInput (f := fun (p : Tape × Table) k => (k,read k p.2 == 0)) keys
    (key.prod (beq cost (const 0)))).of_enc_eq ?_
  intro p
  rfl

private theorem separates_poly :
    ComputableInPolyTime (fun p : Words × Names => separates p.1 p.2) (encPair As Ns) B := by
  let d := encPair As Ns
  let pair := encPair d A
  let base := fst pair A
  let a := base.snd'
  let b := snd pair A
  let s := base.fst'.snd'
  let pa := project_poly.comp (s.prod a.fst')
  let pb := project_poly.comp (s.prod b.fst')
  let okay := bool_or' (bool_not.comp (beq pa pb)) (beq a.snd' b.snd')
  let rows := fst As Ns
  let inner := allWithInput (test := fun (p : (Words × Names) × (Names × Bool)) (x : Names × Bool) =>
      project p.1.2 p.2.1 != project p.1.2 x.1 || p.2.2 == x.2)
    (rows.comp (fst d A)) okay
  unfold separates
  exact allWithInput (test := fun (p : Words × Names) (x : Names × Bool) => p.1.all fun y =>
    project p.2 x.1 != project p.2 y.1 || x.2 == y.2) rows inner

private theorem candidates_poly : ComputableInPolyTime candidates Ns Ss := by
  let root := encPair Ss U
  let entry := snd root Ns
  let count := (fst root Ns).snd'
  let yes := beq ((length_list N).comp entry) count
  let keep := filterWithInput (test := fun (p : List Names × Nat) s => s.length == p.2) (fst Ss U) yes
  let bySize := flatMapWithInput (f := fun (ss : List Names) n => ss.filter fun p => p.length == n)
    (const (encIn := Ss) (encOut := encList U) (List.range 4)) keep
  exact bySize.comp (Pendant.alternatives_poly 3)

private theorem support_poly :
    ComputableInPolyTime (fun p : Names × Words => support p.1 p.2) (encPair Ns As) Ns := by
  let d := encPair Ns As
  let args := fst d Ns
  let option := findWithInput (test := fun (p : Names × Words) s => separates p.2 s)
    (candidates_poly.comp (fst Ns As)) (separates_poly.comp (args.snd'.prod (snd d Ns)))
  exact optionGetDWithInput option (fst Ns As)

private theorem price_poly :
    ComputableInPolyTime (fun p : (Words × Names) × Names => price p.1.1 p.1.2 p.2)
      (encPair (encPair As Ns) Ns) N := by
  let d := encPair (encPair As Ns) Ns
  let root := fst d A
  let row := snd d A
  let viewed := project_poly.comp (root.fst'.snd'.prod row.fst')
  let valid := bool_or' (bool_not.comp (beq viewed root.snd')) row.snd'
  let keep := allWithInput (test := fun (p : (Words × Names) × Names) (row : Names × Bool) =>
      project p.1.2 row.1 != p.2 || row.2)
    (fst (encPair As Ns) Ns).fst' valid
  unfold price
  exact keep.ite (const 0) (const 1)

private theorem correction_poly :
    ComputableInPolyTime (fun p : Tape × Table => correction p.1 p.2) (encPair encStage T) T := by
  let d := encPair Ns As
  let prepared := ((snd encStage T).fst').prod live_poly
  let support := support_poly
  let root := fst d Ns
  let params := root.snd'.prod (support.comp root)
  have form := tableOf_poly 3 support (price_poly.comp (params.prod (snd d Ns)))
  exact form.comp prepared

theorem withTape_poly :
    ComputableInPolyTime (fun p : Tape × Network => withTape p.1 p.2) (encPair encStage F) F :=
  mapWithInput (f := fun (p : Tape × Network) t => correction p.1 t)
    (snd encStage F) (correction_poly.comp ((fst (encPair encStage F) T).fst'.prod (snd (encPair encStage F) T)))

#print axioms frame_poly
#print axioms prepareFrame_poly
#print axioms withTape_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame
