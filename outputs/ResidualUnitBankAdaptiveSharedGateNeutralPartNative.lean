import ResidualUnitBankAdaptiveSharedGateNeutralPart

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows)

set_option maxHeartbeats 1750000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev Q := encPair C N
private abbrev T := encPair Q N

theorem neighbors_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => neighbors p.1 p.2) Q K := by
  have singleton := cons' (snd C N) (const ([] : Names))
  exact (CNF.computableInPolyTime_distinctVars N).comp
    (TwoTerminal.localRows_poly.comp ((fst C N).prod singleton))

theorem check_poly : ComputableInPolyTime (fun p : Query × Nat => check p.1.1 p.1.2 p.2) T B := by
  let W := encPair T K
  let saved := fst W N
  let x := snd W N
  let root := saved.fst'.fst'.snd'
  let seed := saved.fst'.snd'
  have privateCode := bool_or' (beq x seed) (bool_not.comp (contains saved.snd' x))
  have evalAt (b : Bool) := CNF.computableInPolyTime_eval (σ := fun (p : (Query × Nat) × Names) x =>
    model p.2 p.1.2 p.1.1.2 b x) (fst T K).fst'.fst'
    ((beq x root).ite (const b) privateCode)
  have records := neighbors_poly.comp ((fst Q N).fst'.prod (snd Q N))
  exact (bool_and' (evalAt false) (evalAt true)).comp (id'.prod records)

theorem accepts_poly : ComputableInPolyTime (fun p : Query × Names => accepts p.1 p.2) (encPair Q K) B := by
  let p := fst Q K
  let s := snd Q K
  let rows := TwoTerminal.localRows_poly.comp (p.fst'.prod s)
  let ctx := rows.prod p.snd'
  have issued := anyWithInput (test := fun (q : Query × Names) v => check q.1.1 q.1.2 v)
    (snd Q K) (check_poly.comp ((fst (encPair Q K) N).fst'.prod (snd (encPair Q K) N)))
  exact issued.comp (ctx.prod s)

theorem qualified_poly : ComputableInPolyTime qualified Q (encList K) :=
  filterWithInput BinaryTorsoPath.Articulation.regions_poly accepts_poly

theorem areas_poly : ComputableInPolyTime areas C (encList K) :=
  flatMapWithInput (f := fun f v => qualified (f,v)) (CNF.computableInPolyTime_distinctVars N) qualified_poly

theorem contract_poly : ComputableInPolyTime contract C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

theorem from_prepared_poly : ComputableInPolyTime fromPrepared C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly leaf_poly (SharedGate.run_poly.comp contract_poly)

attribute [local irreducible] ComputableInPolyTime in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have collect : ComputableInPolyTime (fun f : CNF Nat => SharedGate.prepare f.unitPropagate) C C :=
    SharedGate.prepare_poly.comp Probe.unit_poly
  exact from_prepared_poly.comp collect

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart
