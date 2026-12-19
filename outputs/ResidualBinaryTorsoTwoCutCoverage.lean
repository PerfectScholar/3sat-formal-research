import ResidualBinaryTorsoTwoCut

namespace CanonicalResidual.BinaryTorsoPath.TwoCut

open Cslib.Logic.PL Cslib.Complexity

def vertex (last offset i : Nat) : Nat :=
  if i == 0 then 0 else if i == last then 1 else offset+2*i

def neutralRoute (n offset : Nat) : CNF Nat :=
  (List.range n).flatMap fun i =>
    let x := vertex n offset i
    let m := offset+2*i+1
    let y := vertex n offset (i+1)
    [[(x,true),(m,true),(y,true)],[(x,false),(m,false),(y,false)]]

def signedRoute (n offset : Nat) (twist : Bool) : CNF Nat :=
  (List.range n).flatMap fun i =>
    let x := vertex n offset i
    let m := offset+2*i+1
    let y := vertex n offset (i+1)
    let s := twist && (i+1 == n)
    [[(x,true),(m,true),(y,s)],[(x,true),(m,false),(y,s)],
      [(x,false),(m,true),(y,!s)],[(x,false),(m,false),(y,!s)]]

def theta (n : Nat) : CNF Nat := neutralRoute n 10 ++ neutralRoute n 100 ++ neutralRoute n 200

def signedTheta (twist : Bool) : CNF Nat :=
  signedRoute 2 10 false ++ signedRoute 2 100 twist ++ neutralRoute 2 200

def singleCounts (f : CNF Nat) : List Nat :=
  f.distinctVars.map fun v => (Articulation.regions (f,v)).length

theorem smallTopology :
    (singleCounts (theta 2)).all (· == 1) = true ∧ (regions (theta 2,(0,1))).length = 3 := by
  exact ⟨rfl,rfl⟩

theorem signedSameSupport :
    (signedTheta false).map (List.map Prod.fst) = (signedTheta true).map (List.map Prod.fst) := rfl

set_option maxHeartbeats 3500000 in
theorem signedProfiles :
    inspect (signedTheta false,(0,1)) = ((some true,some false),(some false,some true)) ∧
    inspect (signedTheta true,(0,1)) = ((some false,some false),(some false,some false)) := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
#eval
  let f := theta 5
  ((singleCounts f).all (· == 1),(regions (f,(0,1))).map List.length)

end CanonicalResidual.BinaryTorsoPath.TwoCut
