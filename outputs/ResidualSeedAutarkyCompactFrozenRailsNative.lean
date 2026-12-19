import ResidualSeedAutarkyCompactFrozenRails
import ResidualSeedAutarkyCompactRailAliasNative
import ResidualScopeGuardAnchorChainNative

namespace CanonicalResidual.SeedAutarky.Compact.FrozenRails

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 16000
set_option maxHeartbeats 4600000
attribute [local irreducible] ComputableInPolyTime frozen impossible payloadWith

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev O := GuardImplicationTable.encOracle

theorem impossible_poly : ComputableInPolyTime (fun x : Oracle × Nat => impossible x.1 x.2) (encPair O N) B := by
  let input := encPair O N
  let name := snd O N
  let lit (b : Bool) := name.prod (const (encIn := input) (encOut := B) b)
  unfold impossible
  exact GuardImplicationTable.precedes_poly.comp ((fst O N).prod ((lit true).prod (lit false)))

theorem frozen_poly : ComputableInPolyTime frozen C Ns := by
  let ctx := encPair O Ns
  let x := fst ctx N
  let name := snd ctx N
  let check := impossible_poly.comp (x.fst'.prod name)
  unfold frozen
  exact (filterWithInput (test := fun (x : Oracle × List Nat) v => impossible x.1 v) (snd O Ns) check).comp
    (RailAlias.readBinary_poly.prod (CNF.computableInPolyTime_distinctVars N))

theorem payloadWith_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => payloadWith p.1 p.2)
    (encPair C Ns) C := by
  let lit := (id' (encIn := N)).prod (const (encOut := B) false)
  have rows : ComputableInPolyTime pins Ns R := map lit
  unfold payloadWith
  exact GuardAnchorChain.remainder_poly.comp ((fst C Ns).prod (rows.comp (snd C Ns)))

#print axioms impossible_poly
#print axioms frozen_poly
#print axioms payloadWith_poly

end CanonicalResidual.SeedAutarky.Compact.FrozenRails
