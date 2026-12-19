import ResidualAffineSignalDependence
import ResidualAffineSignalFreeProjectionNative

namespace CanonicalResidual.AffineSignalProjection.Dependence

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open FreeProjection (Formula number)

set_option maxRecDepth 5800
set_option maxHeartbeats 950000

private abbrev N := encNat
private abbrev B := encBool
private abbrev S := encList N
private abbrev SS := encList S
private abbrev L := encPair S B
private abbrev Row := encList L
private abbrev F := encCNFOver S
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev ES := XORSAT.encoding
private abbrev BN := encPair N E
private abbrev BNs := encList BN
private abbrev I := encPair S encUnary
private abbrev T := encPair SS S

private theorem axis_poly : ComputableInPolyTime axis N N := binary_mul' (const 2) id'
private theorem label_poly : ComputableInPolyTime label N N := binary_add' axis_poly (const 1)

private theorem chartRow_poly : ComputableInPolyTime chartRow I E := by
  let head := label_poly.comp (unary_to_binary.comp (snd S encUnary))
  let axes := (ComputableInPolyTime.map axis_poly).comp (fst S encUnary)
  exact encAffineEquation_mk_polyTime N (cons' head axes) (const false)

theorem chart_poly : ComputableInPolyTime chart SS ES :=
  (ComputableInPolyTime.map chartRow_poly).comp (zipIdx S)

private theorem hidden_poly : ComputableInPolyTime hidden SS S :=
  (ComputableInPolyTime.map axis_poly).comp
    ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp (flatten N))

set_option maxHeartbeats 2400000 in
theorem relations_poly : ComputableInPolyTime relations SS ES := by
  let input : ComputableInPolyTime (fun ss => (chart ss,hidden ss)) SS (encPair ES S) :=
    chart_poly.prod hidden_poly
  exact (AffineRows.project_poly.comp input).of_enc_eq (fun _ => rfl)

private theorem number_poly : ComputableInPolyTime number T N :=
  unary_to_binary.comp (idxOfWithInput (fst SS S) (snd SS S))

theorem retained_poly : ComputableInPolyTime retained SS SS := by
  let active := AffineRows.labels_poly.comp relations_poly
  let payload := encPair S SS
  let context := fst payload S
  let candidate := snd payload S
  let num := label_poly.comp (number_poly.comp (context.snd'.prod candidate))
  let test := contains context.fst' num
  let filter := filterWithInput
    (test := fun (data : List Nat × List Signal) s => data.1.contains (label (number (data.2,s))))
    (snd S SS) test
  exact filter.comp (active.prod id')

private theorem body_poly {site : List Signal × Signal → Nat}
    (key : ComputableInPolyTime site T N) :
    ComputableInPolyTime (fun p : List Signal × Formula => p.2.relabel fun s => site (p.1,s))
      (encPair SS F) C := by
  let middle := encPair SS Row
  let q := fst middle L
  let l := snd middle L
  let emit := (key.comp (q.fst'.prod l.fst')).prod l.snd'
  let row := mapWithInput (encB := encPair N B) (f := fun (p : List Signal × Clause Signal) (l : Literal Signal) =>
    (site (p.1,l.1),l.2)) (snd SS Row) emit
  let outer := fst (encPair SS F) Row
  let current := snd (encPair SS F) Row
  exact mapWithInput (encB := encClause N) (f := fun (p : List Signal × Formula) (r : Clause Signal) =>
    r.relabel fun s => site (p.1,s)) (snd SS F) (row.comp (outer.fst'.prod current))

theorem compile_poly : ComputableInPolyTime compile F (encPair XORSAT.encoding C) := by
  let body := (body_poly (label_poly.comp number_poly)).comp
    (FreeProjection.supports_poly.prod (id' (encIn := F)))
  exact (((relations_poly.comp FreeProjection.supports_poly).prod body).comp FreeProjection.normalize_poly)

private theorem binding_poly : ComputableInPolyTime FreeProjection.binding T BN :=
  number_poly.prod (encAffineEquation_mk_polyTime N (snd SS S) (const false))

theorem prepareTogether_poly : ComputableInPolyTime prepareTogether F (encPair C BNs) := by
  let binary := (body_poly number_poly).comp (FreeProjection.supports_poly.prod (id' (encIn := F)))
  let binds := mapWithInput (f := fun (ss : List Signal) s => FreeProjection.binding (ss,s))
    retained_poly binding_poly
  exact (binary.prod (binds.comp FreeProjection.supports_poly)).comp FreeProjection.normalize_poly

theorem stripTogether_poly : ComputableInPolyTime stripTogether F (encOption F) :=
  project_poly.comp prepareTogether_poly

end CanonicalResidual.AffineSignalProjection.Dependence
