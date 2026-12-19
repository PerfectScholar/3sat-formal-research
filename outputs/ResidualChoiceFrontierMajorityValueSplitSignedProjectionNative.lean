import ResidualChoiceFrontierMajorityValueSplitSignedProjection
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

private abbrev V := encOption encBool
private abbrev N := encList encNat
private abbrev T := encPair N (encList (encList V))
private abbrev F := encList T
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair encNat encNat
private abbrev W := encList P
private abbrev Q := encPair F N
private abbrev X := encPair F W

private theorem decodePin_poly : ComputableInPolyTime decodePin L T := by
  let scope := cons' (fst encNat encBool) (const ([] : List Nat))
  exact (snd encNat encBool).ite (scope.prod (const [[escape]])) (scope.prod (const [[before],[after]]))

theorem canRead_poly : ComputableInPolyTime (fun q : Network × Clause Nat => canRead q.1 q.2)
    (encPair F R) encBool :=
  Wide.satisfiableBySweep_poly.comp (listAppend' (fst F R) ((map decodePin_poly).comp (snd F R)))

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem compile_poly : ComputableInPolyTime (fun q : Network × List Nat => compile q.1 q.2) Q encCNF := by
  let context := (fst Q R).fst'
  let pins := (map flip_poly).comp (snd Q R)
  exact filterWithInput (test := fun (q : Network × List Nat) (c : Clause Nat) => !(canRead q.1 (c.map flip)))
    (CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (snd F N))
    (bool_not.comp (canRead_poly.comp (context.prod pins)))

private theorem complementary_poly : ComputableInPolyTime (fun q : Network × (Nat × Nat) => complementary q.1 q.2)
    (encPair F P) encBool := by
  let ts := fst F P
  let pair := snd F P
  have pins (b : Bool) : ComputableInPolyTime (fun q : Network × (Nat × Nat) => [(q.2.1,b),(q.2.2,b)])
      (encPair F P) R :=
    cons' (pair.fst'.prod (const b)) (cons' (pair.snd'.prod (const b)) (const []))
  exact bool_and' (bool_not.comp (canRead_poly.comp (ts.prod (pins false))))
    (bool_not.comp (canRead_poly.comp (ts.prod (pins true))))

private theorem allComplementary_poly :
    ComputableInPolyTime (fun p : Network × Ports => p.2.all (complementary p.1)) X encBool := by
  let query := (fst X P).fst'.prod (snd X P)
  have direct := complementary_poly.comp query
  have step : ComputableInPolyTime (fun p : (Network × Ports) × (Nat × Nat) => complementary p.1.1 p.2)
      (encPair X P) encBool := direct.of_enc_eq (fun _ => rfl)
  have scan := allWithInput (encIn := X) (encA := P)
    (test := fun (q : Network × Ports) (p : Nat × Nat) => complementary q.1 p) (snd F W) step
  exact scan.of_enc_eq (fun _ => rfl)

private theorem compileGuard_poly :
    ComputableInPolyTime (fun p : Network × Ports => Wide.recognizes p.1 && p.2.all (complementary p.1)) X encBool :=
  bool_and' (Wide.recognizes_poly.comp (fst F W)) allComplementary_poly

private theorem projectedFormula_poly :
    ComputableInPolyTime (fun p : Network × Ports => compile p.1 (p.2.map Prod.fst)) X encCNF := by
  let names := (map (fst encNat encNat)).comp (snd F W)
  have produce := compile_poly.comp ((fst F W).prod names)
  exact produce.of_enc_eq (fun _ => rfl)

theorem compileChecked_poly : ComputableInPolyTime (fun p : Network × Ports => compileChecked p.1 p.2)
    X (encOption encCNF) := by
  have success : ComputableInPolyTime (fun p : Network × Ports => some (compile p.1 (p.2.map Prod.fst)))
      X (encOption encCNF) := (optionSome encCNF).comp projectedFormula_poly
  exact (compileGuard_poly.ite success (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier
