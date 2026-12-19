import ResidualScopeGuardWitnessPropagationSignals
import ResidualScopeGuardWitnessPropagationEnvelopeNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Envelope (exterior heads lowerRules force heads_poly force_poly)

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Row := encPair R R
private abbrev T := encBoard

abbrev encTrace := encPair Ns Ns
abbrev encTrial := encPair N (encPair encTrace encTrace)
abbrev encCatalog := encPair encTrace (encList encTrial)
abbrev encTerm := encPair (encOption L) B

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem pin_poly : ComputableInPolyTime (fun p : Board × Literal Nat => pin p.1 p.2) (encPair T L) T := by
  let P := encPair T L
  let q := fst P Row
  let r := snd P Row
  have has := PureSweep.contains_poly.comp (r.fst'.prod q.snd')
  have lacks : ComputableInPolyTime (fun p : (Board × Literal Nat) × Propagation.Record => !p.2.1.contains p.1.2)
      (encPair P Row) B := bool_not.comp has
  have kept := filterWithInput (test := fun (p : Board × Literal Nat) (r : Propagation.Record) => !r.1.contains p.2)
    (fst T L) lacks
  let ctx := fst (encPair P Row) L
  have exclusions := beq (snd (encPair P Row) L) (negate_poly.comp ctx.fst'.snd')
  have other : ComputableInPolyTime (fun p : ((Board × Literal Nat) × Propagation.Record) × Literal Nat =>
      p.2 != p.1.1.2.negate) (encPair (encPair P Row) L) B := bool_not.comp exclusions
  have trim := filterWithInput (test := fun (p : (Board × Literal Nat) × Propagation.Record) l => l != p.1.2.negate)
    r.fst' other
  exact mapWithInput (f := fun (p : Board × Literal Nat) (r : Propagation.Record) =>
    (r.1.filter (· != p.2.negate),r.2)) kept (trim.prod r.snd')

private theorem lower_poly : ComputableInPolyTime lowerRules T C := by
  unfold lowerRules
  exact filterWithInput (test := force) heads_poly force_poly

theorem trace_poly : ComputableInPolyTime trace T encTrace :=
  (HornSAT.computableInPolyTime_forced.comp lower_poly).prod (HornSAT.computableInPolyTime_forced.comp heads_poly)

theorem trial_poly : ComputableInPolyTime (fun p : Board × Nat => trial p.1 p.2) (encPair T N) encTrial := by
  let v := snd T N
  have phase (s : Bool) := trace_poly.comp (pin_poly.comp ((fst T N).prod (v.prod (const s))))
  exact v.prod ((phase false).prod (phase true))

theorem catalog_poly : ComputableInPolyTime catalog T encCatalog := by
  have outs : ComputableInPolyTime exterior T C := map (fst R R)
  have names := (CNF.computableInPolyTime_distinctVars N).comp outs
  have probes := mapWithInput (f := fun (b : Board) v => trial b v) names trial_poly
  exact trace_poly.prod probes

private theorem agrees_poly : ComputableInPolyTime (fun p : Trace × Nat => agrees p.1 p.2)
    (encPair encTrace N) B := by
  let state := fst encTrace N
  let name := snd encTrace N
  exact beq (contains state.fst' name) (contains state.snd' name)

private theorem certified_poly : ComputableInPolyTime (fun p : Trial × Nat => certified p.1 p.2)
    (encPair encTrial N) B := by
  let t := (fst encTrial N).snd'
  let v := snd encTrial N
  exact bool_and' (agrees_poly.comp (t.fst'.prod v)) (agrees_poly.comp (t.snd'.prod v))

private theorem decode_poly : ComputableInPolyTime (fun p : Trial × Nat => decode p.1 p.2)
    (encPair encTrial N) encTerm := by
  let t := fst encTrial N
  let v := snd encTrial N
  have l := contains t.snd'.fst'.fst' v
  have r := contains t.snd'.snd'.fst' v
  exact (beq l r).ite ((const (encOut := encOption L) none).prod l)
    (((optionSome L).comp (t.fst'.prod r)).prod (const false))

theorem select_poly : ComputableInPolyTime (fun p : Catalog × Nat => select p.1 p.2)
    (encPair encCatalog N) (encOption encTerm) := by
  let P := encPair encCatalog N
  let c := fst encCatalog N
  let v := snd encCatalog N
  have same := agrees_poly.comp (c.fst'.prod v)
  have initial := (optionSome encTerm).comp ((const (encOut := encOption L) none).prod (contains c.fst'.fst' v))
  have test : ComputableInPolyTime (fun p : (Catalog × Nat) × Trial => certified p.2 p.1.2)
      (encPair P encTrial) B := certified_poly.comp ((snd P encTrial).prod (fst P encTrial).snd')
  have search := findWithInput (test := fun (p : Catalog × Nat) t => certified t p.2) c.snd' test
  have read := decode_poly.comp ((snd P encTrial).prod (fst P encTrial).snd')
  exact same.ite initial (optionMapWithInput (f := fun (p : Catalog × Nat) t => decode t p.2) search read)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals
