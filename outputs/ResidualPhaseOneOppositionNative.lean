import ResidualPhaseOneOppositionScan
import ResidualPhasePrimeBasisNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.ProjectionWidth.OneOpposition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := BinarySubstitution.encCNF
private abbrev P := encPair C C
private abbrev E := encPair P encNat
private abbrev ERow := encPair E R

set_option maxHeartbeats 1800000

theorem visible_poly : ComputableInPolyTime visible E R := by
  let request := fst E L
  let lit := snd E L
  exact filterWithInput (test := fun (p : Query) (l : Literal Nat) => l.1 != p.2)
    (PrimeBasis.vocabulary_poly.comp (fst P encNat)) (bool_not.comp (beq lit.fst' request.snd'))

theorem ready_poly : ComputableInPolyTime ready E encBool := Unate.consistent_poly.comp visible_poly

private theorem sliced_poly (b : Bool) : ComputableInPolyTime (fun q => sliced q b) E P := by
  let phases := fst P encNat
  let guard := (snd P encNat).prod (const (encOut := encBool) b)
  have left := TwoTerminal.restrict_poly.comp (phases.fst'.prod guard)
  have right := TwoTerminal.restrict_poly.comp (phases.snd'.prod guard)
  exact left.prod right

private theorem alignRow_poly : ComputableInPolyTime (fun p : Query × Clause Nat => alignRow p.1 p.2) ERow R := by
  let request := fst ERow L
  exact filterWithInput (test := fun (p : Query × Clause Nat) l => p.2.contains l)
    (visible_poly.comp (fst E R)) (contains request.snd' (snd ERow L))

theorem clausesAt_poly (b : Bool) : ComputableInPolyTime (fun q => clausesAt q b) E C :=
  mapWithInput (f := fun (q : Query) r => alignRow q r) (PrimeBasis.render_poly.comp (sliced_poly b)) alignRow_poly

theorem cache_poly : ComputableInPolyTime cache E P := (clausesAt_poly false).prod (clausesAt_poly true)

private theorem jobs_poly : ComputableInPolyTime jobs P C :=
  (AutarkyProfile.dedup_poly R).comp (listAppend' (fst C C) (snd C C))

private theorem addGuard_poly :
    ComputableInPolyTime (fun p : Query × Clause Nat => addGuard p.1.1 p.1.2 p.2) ERow R := by
  let ctx := fst E R
  let row := snd E R
  let check := bool_not.comp (contains ctx.fst'.fst' row)
  let phase := check.ite ctx.fst'.fst' ctx.fst'.snd'
  have shared := PrimeBasis.hits_poly.comp (phase.prod row)
  have literal := ctx.snd'.prod (bool_not.comp check)
  exact shared.ite row (cons' literal row)

theorem rebuild_poly : ComputableInPolyTime rebuild E C := by
  have rewrite : ComputableInPolyTime (fun q : Query => (jobs q.1).map (addGuard q.1 q.2)) E C :=
    mapWithInput (f := fun (q : Query) r => addGuard q.1 q.2 r) (jobs_poly.comp (fst P encNat)) addGuard_poly
  exact rewrite.comp (cache_poly.prod (snd P encNat))

theorem formThree_poly : ComputableInPolyTime formThree E (encOption C) :=
  (bool_and' ready_poly ((computableInPolyTime_all_length_le 3).comp rebuild_poly)).ite
    ((optionSome C).comp rebuild_poly) (const none)

end CanonicalResidual.ProjectionWidth.OneOpposition

#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.rebuild_poly
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.formThree_poly
