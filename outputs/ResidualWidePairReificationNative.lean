import ResidualWidePairReification
import ResidualWidePairSupportNative

namespace CanonicalResidual.WidePairSupport.Reification

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit Family Support letters)
open OneRowAbsorption (ready)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev G := encList P
private abbrev K := encPair C R

theorem allPairs_poly : ComputableInPolyTime allPairs R G := by
  let ctx := encPair R L
  let packed := ((snd R L).comp (fst ctx L)).prod (snd ctx L)
  have row : ComputableInPolyTime (fun p : Clause Nat × Lit => p.1.map (p.2,·)) ctx G :=
    mapWithInput (f := fun (p : Clause Nat × Lit) r => (p.2,r)) (fst R L) packed
  exact flatMapWithInput (f := fun (scope : Clause Nat) l => scope.map (l,·)) id' row

private theorem ban_poly : ComputableInPolyTime ban P R := by
  let negate : ComputableInPolyTime (fun l : Lit => l.negate) L L := (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (negate.comp (fst L L)) (cons' (negate.comp (snd L L)) (const []))

theorem blocks_poly : ComputableInPolyTime (fun p : Clause Nat × Family => blocks p.1 p.2) (encPair R G) C := by
  let pair := encPair R G
  let test := bool_not.comp (contains (fst pair P).snd' (snd pair P))
  have kept := filterWithInput (test := fun (p : Clause Nat × Family) e => !p.2.contains e)
    (allPairs_poly.comp (fst R G)) test
  exact (map ban_poly).comp kept

private theorem alphabet_poly : ComputableInPolyTime alphabet C R :=
  ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp (filter (unary_lt' (const 2) (length_list L)))

theorem attach_poly : ComputableInPolyTime (fun p : CNF Nat × Family => attach p.1 p.2) (encPair C G) C :=
  listAppend' (fst C G) (blocks_poly.comp ((alphabet_poly.comp (fst C G)).prod (snd C G)))

private theorem ready_poly : ComputableInPolyTime ready C G :=
  WidePairSupport.close_poly.comp ((snd B (encPair K G)).comp WidePairSupport.prepare_poly)

theorem compile_poly : ComputableInPolyTime compile C C := attach_poly.comp (id'.prod ready_poly)

end CanonicalResidual.WidePairSupport.Reification
