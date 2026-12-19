import ResidualSeedAutarkyCompactBoundaryTablesClosure
import ResidualSeedAutarkyCompactBoundaryTablesGaugeNative
import ResidualProbeSharedSeedPairCoverEliminateClausesNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev T := encPair Ns (encPair Ns (encList (encPair Ns (encPair B Ns))))
private abbrev Ts := encList T
private abbrev F := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList F
private abbrev Out := encOption B

set_option maxRecDepth 20500
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime table Polarity.build Gauge.finish
attribute [local irreducible] CoverEliminate.Polarity.compress CoverEliminate.Stabilizer.reduce
attribute [local irreducible] CoverEliminate.Stabilizer.merged close pack

private theorem clauseFactor_poly : ComputableInPolyTime clauseFactor R F := by
  let scope := (AutarkyProfile.dedup_poly N).comp (map (fst N B))
  let rd := CoverEliminate.Clauses.rowEval_poly
  exact CoverEliminate.tableOf_poly 3 scope (rd.ite (const 0) (const 1))

theorem pack_poly : ComputableInPolyTime pack C Net := by
  unfold pack
  exact ComputableInPolyTime.map clauseFactor_poly

private theorem fastReject_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => fastReject p.1 p.2) (encPair C L) B := by
  let l := snd C L
  let pin := TwoTerminal.restrict_poly.comp ((fst C L).prod (l.fst'.prod (bool_not.comp l.snd')))
  let binary := ForcedBatch.binary_poly.comp pin
  exact (GuardImplicationTable.build_poly.comp binary).fst'

private theorem fastForced_poly : ComputableInPolyTime fastForced C R := by
  let each (b : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,b)) (encPair Ns N) L :=
    (snd Ns N).prod (const b)
  let names : ComputableInPolyTime ConsequenceClosure.signedNames Ns R :=
    flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
      (cons' (each false) (cons' (each true) (const [])))
  exact filterWithInput (test := fastReject) (names.comp (CNF.computableInPolyTime_distinctVars N)) fastReject_poly

private theorem fastRestrict_poly : ComputableInPolyTime fastRestrict C C :=
  (foldl_spec (encA := L) (encL := R) (step := fun (f : CNF Nat) (l : Literal Nat) => CNF.restrict f l.1 l.2)
    fastForced_poly id' TwoTerminal.restrict_poly
    (fun x _ g => Minimum.bits g ≤ Minimum.bits x) (fun _ => le_rfl)
    (fun _ _ g l _ h => (ForcedBatch.restrict_one_bits g l).trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1

theorem close_poly : ComputableInPolyTime close Net C := by
  have count0 := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have count : ComputableInPolyTime CNF.numVars C encUnary :=
    count0.of_enc_eq (fun f => congrArg encUnary (CNF.length_distinctVars f).symm)
  have native := (iterate_spec count id' fastRestrict_poly
    (fun (f : CNF Nat) _ g => Minimum.bits g ≤ Minimum.bits f)
    (fun _ => le_rfl) (fun _ _ g _ h => by rw [fastRestrict_exact]; exact (ForcedBatch.restrict_bits g).trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1
  apply (native.comp CoverEliminate.Clauses.decode_poly).of_enc_eq
  intro ts
  have same : fastRestrict = ForcedBatch.restrict := funext fastRestrict_exact
  simp only [close,Function.comp_apply,same,settle_exact]

private theorem choice_poly {left right : CoverEliminate.Network → Option Bool}
    (first : ComputableInPolyTime left Net Out) (later : ComputableInPolyTime right Net Out) :
    ComputableInPolyTime (fun ts => (left ts).orElse fun _ => right ts) Net Out := by
  let eval := optionElimWithInput (body := fun (_ : CoverEliminate.Network) b => some b)
    first later ((optionSome B).comp (snd Net B))
  exact eval.of_enc_eq (fun ts => by cases left ts <;> rfl)

theorem finishStable_poly : ComputableInPolyTime finishStable Net Out :=
  choice_poly Gauge.finish_poly (Gauge.finish_poly.comp (pack_poly.comp close_poly))

theorem finishPolarity_poly : ComputableInPolyTime finishPolarity Net Out :=
  choice_poly Gauge.finish_poly (finishStable_poly.comp
    (CoverEliminate.Stabilizer.reduce_poly.comp CoverEliminate.Stabilizer.merged_poly))

private theorem evaluation_poly :
    ComputableInPolyTime (fun p : List Tile × Nat => evaluation p.1 p.2) (encPair Ts N) Out := by
  let root := encPair Ts N
  let args := fst root T
  let item := snd root T
  let pairs := table_poly.comp (args.snd'.prod item)
  let net := mapWithInput (f := fun (p : List Tile × Nat) t => table p.2 t) (fst Ts N) pairs
  exact finishPolarity_poly.comp (CoverEliminate.Polarity.compress_poly.comp net)

theorem probe_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => probe p.1 p.2) (encPair C N) Out := by
  let recipe := encPair C N
  let found := Polarity.build_poly.comp (fst C N)
  let check := evaluation_poly.comp ((snd recipe Ts).prod (fst recipe Ts).snd')
  let out := optionElimWithInput (body := fun (p : CNF Nat × Nat) boxes => evaluation boxes p.2)
    found (const none) check
  refine out.of_enc_eq ?_
  intro p
  unfold probe
  dsimp only [Function.comp_apply]
  cases Polarity.build p.1 <;> rfl

theorem sat_poly : ComputableInPolyTime sat C Out :=
  probe_poly.comp ((id' (encIn := C)).prod BinaryTorsoPath.Cycle.fresh_poly)

#print axioms close_poly
#print axioms finishPolarity_poly
#print axioms probe_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure
