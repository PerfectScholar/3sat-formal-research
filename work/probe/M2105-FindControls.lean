import ResidualSeedAutarkyCompactSingleRail
import ResidualSeedAutarkyCompactRailAliasControls

open Cslib.Logic.PL
open CanonicalResidual
open AutarkyWidth (rail)
open SeedAutarky.Compact
open SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls (naeAt)
open SeedAutarky.Compact.Paired.RegionalProjection.Release.Controls (tied)
open SeedAutarky.Compact.RailAlias (readBinary equalRails testPair changed reduced)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

def forcedCopies : CNF Nat :=
  [[(0,false)],[(0,true),(2,true)],[(2,false),(3,true)],[(3,false),(2,true)],
   [(1,false)],[(1,true),(4,true)],[(4,false),(5,true)],[(5,false),(4,true)]]

def side (o : SeedAutarky.Compact.Oracle)
    (u v : Nat) : Bool :=
  equalRails o (rail (u,true)) (rail (v,true)) &&
    !testPair o u v false && !testPair o u v true

def oneSided (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let o := readBinary g
  f.distinctVars.flatMap fun u => f.distinctVars.filterMap fun v =>
    if u < v && side o u v then some (u,v,ClauseMinimum.live o (rail (u,true),true)) else none

def profile (f : CNF Nat) :=
  let g := SeedAutarky.Compact.frame f
  let p := RailAlias.prepare f
  let one := SingleRail.moves g
  (g.numVars,(reduced p.1 p.2).numVars,(reduced g one).numVars,
    RailAlias.admits p && RailAlias.ready p,RailAlias.admits (g,one) && RailAlias.ready (g,one),oneSided f)

#eval profile tied
#eval profile forcedCopies
#eval profile [[(0,false)],[(1,false)]]

def next (s : Nat) := (1103515245 * s + 12345) % 2147483648

def row (n s : Nat) : Clause Nat × Nat := Id.run do
  let mut seed := s
  let mut r : Clause Nat := []
  let width := if s % 5 = 0 then 2 else 3
  for _ in [:width] do
    seed := next seed
    let v := (seed / 512) % n
    let b := (seed / 65536) % 2 = 0
    if !r.any (fun l => l.1 == v) then
      r := r ++ [(v,decide b)]
  return (r,seed)

def input (n m s : Nat) : CNF Nat := Id.run do
  let mut seed := s
  let mut f : CNF Nat := []
  for _ in [:m] do
    let (r,newSeed) := row n seed
    seed := newSeed
    if r.length ≥ 2 then f := f ++ [r]
  return f

#eval show IO Unit from do
  let mut count := 0
  for s in [1:1401] do
    let f := input (4 + s % 3) (5 + s % 11) s
    if (oneSided f).any (fun x => x.2.2) then
      IO.println (s,profile f,f)
      count := count + 1
      if count ≥ 8 then break
