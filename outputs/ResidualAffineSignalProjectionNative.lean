import ResidualAffineSignalProjection
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.AffineSignalProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay

set_option maxRecDepth 5600
set_option maxHeartbeats 1680000

private abbrev B := encBool
private abbrev N := encNat
private abbrev S := encList N
private abbrev E := encAffineEquation N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev BN := encPair N E
private abbrev BNs := encList BN
private abbrev Tag := encPair S L
private abbrev Tags := encList Tag
private abbrev G := encPair S R
private abbrev Gs := encList G
private abbrev Q := encPair G B
private abbrev Qs := encList Q
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair O Qs
private abbrev C := encCNF
private abbrev Out := encCNFOver S
private abbrev OutL := encPair S B
private abbrev OutR := encList OutL

private theorem coefficient_poly : ComputableInPolyTime (fun p : List Nat × Nat => XORSAT.coefficient p.1 p.2)
    (encPair S N) B := by
  have bits : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map fun w => decide (w = p.2))
      (encPair S N) encBits := by fun_prop
  exact XORSAT.computableInPolyTime_sum.comp bits

private theorem tag_poly : ComputableInPolyTime
    (fun p : List Nat × Binding => ((PhaseJoin.AffineRows.canonical p.1 p.2.2).vars,(p.2.1,p.2.2.rhs)))
    (encPair S BN) Tag := by
  let job := encPair S BN
  let e := (fst job N).snd'.snd'
  let vars := encAffineEquation_vars_polyTime N e
  let test := coefficient_poly.comp (vars.prod (snd job N))
  let support := filterWithInput (test := fun (q : List Nat × Binding) v => XORSAT.coefficient q.2.2.vars v)
    (fst S BN) test
  let row := snd S BN
  let rhs := encAffineEquation_rhs_polyTime N row.snd'
  exact (support.prod (row.fst'.prod rhs)).of_enc_eq (fun _ => rfl)

theorem normalized_poly : ComputableInPolyTime normalized BNs Tags := by
  let es := ComputableInPolyTime.map (snd N E)
  let names := PhaseJoin.AffineRows.labels_poly.comp es
  let t := fst BNs BN
  exact mapWithInput (f := fun (xs : Bindings) b =>
    ((PhaseJoin.AffineRows.canonical (XORSAT.labels (xs.map Prod.snd)) b.2).vars,(b.1,b.2.rhs))) (id' (encIn := BNs))
    (tag_poly.comp ((names.comp t).prod (snd BNs BN)))

private theorem bucket_poly : ComputableInPolyTime bucket (encPair Tags S) R := by
  let job := fst (encPair Tags S) Tag
  let x := snd (encPair Tags S) Tag
  let chosen := filterWithInput (test := fun (q : List Tagged × Signal) t => t.1 == q.2)
    (fst Tags S) (beq x.fst' job.snd')
  exact (ComputableInPolyTime.map (snd S L)).comp chosen

theorem groups_poly : ComputableInPolyTime groups BNs Gs := by
  let unique := (CanonicalResidual.AutarkyProfile.dedup_poly S).comp (ComputableInPolyTime.map (fst S L))
  let row := (snd Tags S).prod bucket_poly
  let build := mapWithInput (f := fun (ts : List Tagged) s => (s,bucket (ts,s))) unique row
  exact (build.comp normalized_poly).of_enc_eq (fun _ => rfl)

private theorem pins_poly : ComputableInPolyTime pins Q R := by
  let q := fst Q L
  let p := snd Q L
  let sign := bool_xor.comp (q.snd'.prod p.snd')
  exact mapWithInput (f := fun (q : Trial) p => (p.1,q.2 ^^ p.2)) (fst G B).snd' (p.fst'.prod sign)

private theorem trials_poly : ComputableInPolyTime trials Gs Qs := by
  let g := snd Gs G
  let left := g.prod (const (encOut := B) false)
  let right := g.prod (const (encOut := B) true)
  have line := cons' left (cons' right (const (encOut := Qs) []))
  exact flatMapWithInput (f := fun (_ : List Group) g => [(g,false),(g,true)]) (id' (encIn := Gs)) line

private theorem literal_poly : ComputableInPolyTime literal Q OutL :=
  (fst G B).fst'.prod (bool_not.comp (snd G B))

private theorem refusal_poly : ComputableInPolyTime refusal (encPair O Q) B :=
  UnitConsequences.rejects_poly.comp ((fst O Q).prod (pins_poly.comp (snd O Q)))

private theorem units_poly : ComputableInPolyTime units J Out := by
  let job := fst J Q
  let t := snd J Q
  let rejected := filterWithInput (test := fun (q : Job) t => refusal (q.1,t))
    (snd O Qs) (refusal_poly.comp (job.fst'.prod t))
  let line := cons' (literal_poly.comp t) (const (encOut := OutR) [])
  exact mapWithInput (f := fun (_ : Job) t => [literal t]) rejected line

private theorem denies_pair_poly : ComputableInPolyTime deniesPair (encPair (encPair O Q) Q) B := by
  let job := fst (encPair O Q) Q
  let one := job.snd'
  let two := snd (encPair O Q) Q
  let different := bool_not.comp (beq one.fst'.fst' two.fst'.fst')
  let joint := listAppend' (pins_poly.comp one) (pins_poly.comp two)
  exact bool_and' different (UnitConsequences.rejects_poly.comp (job.fst'.prod joint))

private theorem from_trial_poly : ComputableInPolyTime fromTrial (encPair J Q) Out := by
  let job := fst (encPair J Q) Q
  let next := snd (encPair J Q) Q
  let cmp := denies_pair_poly.comp ((job.fst'.fst'.prod job.snd').prod next)
  let bad := filterWithInput (test := fun (q : Job × Trial) t => deniesPair ((q.1.1,q.2),t))
    (fst J Q).snd' cmp
  let line := cons' (literal_poly.comp job.snd') (cons' (literal_poly.comp next) (const (encOut := OutR) []))
  exact mapWithInput (f := fun (q : Job × Trial) t => [literal q.2,literal t]) bad line

private theorem pairs_poly : ComputableInPolyTime pairs J Out :=
  flatMapWithInput (f := fun (q : Job) t => fromTrial (q,t)) (snd O Qs) from_trial_poly

theorem finish_poly : ComputableInPolyTime finish J Out := by
  let dead := (fst O Qs).fst'
  exact (dead.ite (const (encOut := Out) [[]]) (listAppend' units_poly pairs_poly)).of_enc_eq (fun _ => rfl)

private theorem fits_poly : ComputableInPolyTime fits C B := by
  let check := unary_le' (length_list L) (const 2)
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2)) (id' (encIn := C))
    (check.comp (snd C R))

theorem project_poly : ComputableInPolyTime project (encPair C BNs) (encOption Out) := by
  let f := fst C BNs
  let bs := snd C BNs
  let oracle := GuardImplicationTable.build_poly.comp f
  let tests := (trials_poly.comp groups_poly).comp bs
  let output := (optionSome Out).comp (finish_poly.comp (oracle.prod tests))
  exact ((fits_poly.comp f).ite output (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.AffineSignalProjection
