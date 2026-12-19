import ResidualSeedAutarkyCompactSingleRail
import ResidualSeedAutarkyCompactRailAliasNative

namespace CanonicalResidual.SeedAutarky.Compact.SingleRail

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open RailAlias (encMoves readBinary_poly equalRails_poly)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime representative moves

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encCNF

theorem representative_poly : ComputableInPolyTime
    (fun p : (Oracle × List Nat) × Nat => representative p.1.1 p.1.2 p.2) (encPair (encPair O Ns) N) N := by
  let p := encPair O Ns
  let arg := encPair p N
  let inner := fst arg N
  let candidate := snd arg N
  let one := inner.snd'
  let oracle := inner.fst'.fst'
  have seek := findWithInput
    (test := fun (t : (Oracle × List Nat) × Nat) w => RailAlias.equalRails t.1.1 t.2 w)
    (fst p N).snd' (equalRails_poly.comp (oracle.prod (one.prod candidate)))
  refine (optionElimWithInput (body := fun (_ : (Oracle × List Nat) × Nat) w => w)
    seek (snd p N) candidate).of_enc_eq ?_
  intro q
  cases h : q.1.2.find? (RailAlias.equalRails q.1.1 q.2) <;> simp [representative,h]

theorem moves_poly : ComputableInPolyTime moves C encMoves := by
  let names := CNF.computableInPolyTime_distinctVars N
  let source := encPair O Ns
  let picked := (snd source N).prod representative_poly
  unfold moves
  exact (mapWithInput (f := fun (c : Oracle × List Nat) v => (v,representative c.1 c.2 v))
    (snd O Ns) picked).comp (readBinary_poly.prod names)

#print axioms representative_poly
#print axioms moves_poly

end CanonicalResidual.SeedAutarky.Compact.SingleRail
