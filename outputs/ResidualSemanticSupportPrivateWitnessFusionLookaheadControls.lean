import ResidualSemanticSupportPrivateWitnessFusionLookaheadNative
import ResidualSemanticSupportPrivateWitnessFusionForecastControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 6500000
set_option maxRecDepth 30000

def root (f : CNF Nat) : State := initial (Sparse.run (Join.fromCNF f))

def tightInput : CNF Nat :=
  [[(1,true),(2,false),(3,false)],[(1,true),(2,true),(6,false)],[(3,false),(4,false),(6,true)],[(2,true),(4,true),(5,false)],[(1,true),(4,false),(6,true)],[(3,false),(5,true),(6,false)]]

def tightCap : Nat := 3903

def defaultInput : CNF Nat :=
  [[(1,false),(4,true),(11,false)],[(4,true),(5,false),(6,true)],[(7,true),(8,true),(11,true)],[(5,true),(6,true),(8,false)],[(2,true),(7,false),(11,false)],[(1,true),(5,true),(9,true)],[(3,true),(8,false),(9,false)],[(2,false),(9,true),(10,true)],[(2,true),(6,true),(11,true)],[(3,false),(10,true),(11,true)]]

def weakInput : CNF Nat :=
  [[(2,true),(3,false),(8,false)],[(3,true),(4,false),(8,false)],[(2,false),(5,false),(8,false)],[(3,false),(7,true),(9,false)],[(4,false),(7,true),(8,true)],[(2,false),(7,true),(8,true)],[(4,true),(5,true),(9,false)]]

def weakCap : Nat := 5755

def tightRoute : List (Nat × Nat) := [(2,5),(2,3),(2,4)]

def defaultRoute : List (Nat × Nat) := [(2,3),(6,8),(5,6),(0,5),(0,7),(0,2),(0,4)]

def weakRoute : List (Nat × Nat) := [(3,4),(0,3),(0,1),(0,5)]

def defaultWeakInput : CNF Nat :=
  [[(4,false),(9,true),(10,true)],[(3,true),(5,false),(11,true)],[(1,false),(10,false),(11,true)],[(1,true),(4,false),(5,true)],[(6,true),(8,false),(11,false)],[(2,true),(4,false),(6,true)],[(3,false),(5,true),(8,false)],[(4,true),(5,true),(8,false)],[(3,false),(4,true),(6,true)],[(5,false),(9,false),(11,false)],[(1,false),(3,false),(11,false)],[(1,true),(2,false),(9,false)],[(1,true),(2,false),(8,false)]]

def defaultWeakRoute : List (Nat × Nat) := [(5,8),(3,7),(9,10),(1,6),(0,2),(4,5),(1,3),(0,1),(0,4)]

private def lookup (ts : State) (k : Nat × Nat) : Option Job :=
  (offers ts).find? (fun p => p.1.2 == k.1 && p.2.2 == k.2)

def replay (cap : Nat) (ts : State) : List (Nat × Nat) → Option Bool
  | [] => if bits ts ≤ cap then terminal ts else none
  | k :: tail => if bits ts ≤ cap then
      (lookup ts k).bind (fun p => replay cap (replace ts p) tail)
    else none

theorem replay_sound {cap : Nat} {ts : State} {path : List (Nat × Nat)} {b : Bool}
    (hit : replay cap ts path = some b) : DecidingRun cap ts b := by
  induction path generalizing ts with
  | nil =>
    by_cases small : bits ts ≤ cap
    · exact .terminal small (by simpa [replay,small] using hit)
    · simp [replay,small] at hit
  | cons k tail ih =>
    by_cases small : bits ts ≤ cap
    · have done : (lookup ts k).bind (fun p => replay cap (replace ts p) tail) = some b :=
        by simpa [replay,small] using hit
      obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp done
      exact .fusion small (List.mem_of_find?_eq_some hp) (ih rest)
    · simp [replay,small] at hit

def trace (cap : Nat) (ts : State) : Nat → List (Nat × Nat × Option Bool)
  | 0 => []
  | n + 1 => (bits ts,ts.length,terminal ts) :: trace cap (advance cap ts) n

def firstKeys (cap : Nat) (ts : State) : Option (Nat × Nat) :=
  (select cap ts).map fun x => (x.1.1.1.2,x.1.1.2.2)

theorem tight_model : tightInput.eval (fun _ => true) = true := by decide +kernel

theorem default_model : defaultInput.eval (fun _ => true) = true := by decide +kernel

theorem weak_model : weakInput.eval (fun v => v != 8) = true := by decide +kernel

theorem default_weak_model : defaultWeakInput.eval (fun v => v != 10 && v != 11) = true := by decide +kernel

/-- info: (3880, some [2, 4], 3885, false, none, some true) -/
#guard_msgs in
#eval
  let start := root tightInput
  let old := Forecast.advance tightCap start
  (bits start,(Forecast.plan tightCap start).map jobKeys,bits old,continues tightCap old,
    terminal (Forecast.runWithin tightCap start),replay tightCap start tightRoute)

/-- info: (some 3885, 1) -/
#guard_msgs in
#eval
  let start := root tightInput
  ((Forecast.cheapest start).map Prod.snd,
    ((prices start).filter (fun p => p.2 == 3885)).length)

/-- info: (some (2, 5), [(3880, 6, none), (3903, 5, none), (3186, 4, none), (2571, 3, some true), (2571, 3, some true)]) -/
#guard_msgs in
#eval
  let start := root tightInput
  (firstKeys tightCap start,trace tightCap start 5)

/-- info: (7743, 15486, 14140, none, some true, some true) -/
#guard_msgs in
#eval
  let start := root defaultInput
  let cap := 2 * bits start
  let old := Forecast.runWithin cap start
  (bits start,cap,bits old,Forecast.raw defaultInput,replay cap start defaultRoute,raw defaultInput)
/--
info: [(7743, 9, none), (7866, 8, none), (8107, 7, none), (7572, 6, none), (6603, 5, none), (5858, 4, none), (3879, 3, none),
  (1500, 2, some true), (1500, 2, some true)]
-/
#guard_msgs in
#eval
  let start := root defaultInput
  trace (2 * bits start) start 9

/-- info: (5468, some (1, 4), 5461, true, true, none, some true) -/
#guard_msgs in
#eval
  let start := root weakInput
  let stuck := advance weakCap start
  (bits start,firstKeys weakCap start,bits stuck,continues weakCap stuck,(select weakCap stuck).isNone,
    terminal (runWithin weakCap start),replay weakCap start weakRoute)
/-- info: (9927, 19854, 12262, some (1, 4), 14523, true, true, none, some true) -/
#guard_msgs in
#eval
  let start := root defaultWeakInput
  let cap := 2 * bits start
  let fork := (advance cap)^[5] start
  let stuck := advance cap fork
  (bits start,cap,bits fork,firstKeys cap fork,bits stuck,continues cap stuck,
    (select cap stuck).isNone,raw defaultWeakInput,replay cap start defaultWeakRoute)
/-- info: some true -/
#guard_msgs in
#eval Forecast.raw defaultWeakInput
/-- info: (some false, some true) -/
#guard_msgs in
#eval (raw NAE.fano,raw (NAE.fano.drop 2))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead.Controls
