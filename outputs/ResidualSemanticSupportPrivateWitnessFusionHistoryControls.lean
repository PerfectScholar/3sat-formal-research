import ResidualSemanticSupportPrivateWitnessFusionHistoryCache
import ResidualSemanticSupportPrivateWitnessFusionLookaheadControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Controls

open Turing.MultiTapeTM
open Cslib.Logic.PL

set_option maxHeartbeats 2100000
set_option maxRecDepth 19500

private def byKey (es : Layout) (k : Nat) : Option Entry := es.find? (fun e => key e == k)

def followStep (es : Layout) (indices : Nat × Nat) : Option Layout := do
  let a ← byKey es indices.1
  let b ← byKey es indices.2
  if candidate (a.2,b.2) then some (merge es a b) else none

theorem follow_step_exact {ts : State} {es fs : Layout} {ks : Nat × Nat}
    (early : From ts es) (hit : followStep es ks = some fs) : From ts fs := by
  obtain ⟨a,ha,thenA⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,hb,next⟩ := Option.bind_eq_some_iff.mp thenA
  by_cases eligible : candidate (a.2,b.2) = true
  · have eq : merge es a b = fs := by simpa [eligible] using next
    subst fs
    have increasing : key a < key b := by
      simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at eligible
      exact eligible.1
    exact .fusion early (List.mem_of_find?_eq_some ha) (List.mem_of_find?_eq_some hb) increasing
  · simp [eligible] at next

def follow (es : Layout) : List (Nat × Nat) → Option Layout
  | [] => some es
  | k :: tail => (followStep es k).bind fun nxt => follow nxt tail

theorem follow_exact {ts : State} {es fs : Layout} {path : List (Nat × Nat)}
    (early : From ts es) (hit : follow es path = some fs) : From ts fs := by
  induction path generalizing es with
  | nil =>
    have eq : es = fs := Option.some.inj hit
    exact eq ▸ early
  | cons k tail ih =>
    obtain ⟨next,done,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih (follow_step_exact early done) rest

def prefixSizes (es : Layout) : List (Nat × Nat) → List Nat
  | [] => [bits (state es)]
  | k :: tail => bits (state es) :: ((followStep es k).map (fun e => prefixSizes e tail)).getD []

def tight : Layout := seed (Forecast.Lookahead.Controls.root Forecast.Lookahead.Controls.tightInput)

def branchA : List (Nat × Nat) := [(2,5),(2,3),(2,4)]
def branchB : List (Nat × Nat) := [(2,4),(2,5),(2,3)]

private def details (es : Layout) : List (Nat × List Nat × List Nat) :=
  es.map fun e => (key e,blockKeys e.1,scope e)

private def nextPrices (es : Layout) : List (Nat × Nat × Nat) :=
  (Forecast.prices (state es)).map fun (p,cost) => (p.1.2,p.2.2,cost)

private def compare (a b : Option Layout) :
    Option (Bool × Bool × Nat × Nat × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) := do
  let l ← a
  let r ← b
  return (sameLayout l r,state l == state r,bits (state l),bits (state r),nextPrices l,nextPrices r)

/-- info: ([3880, 3903, 3186, 2571], [3880, 3885, 4588, 2571]) -/
#guard_msgs in
#eval (prefixSizes tight branchA,prefixSizes tight branchB)

/--
info: (some [(2, [2, 5, 3, 4], [3, 2, 1, 6]), (0, [0], [1, 2, 3]), (1, [1], [1, 2, 6])],
  some [(2, [2, 4, 5, 3], [1, 3, 6, 2]), (0, [0], [1, 2, 3]), (1, [1], [1, 2, 6])])
-/
#guard_msgs in
#eval ((follow tight branchA).map details,(follow tight branchB).map details)

/-- info: some (true, false, 2571, 2571, [(0, 2, 1220), (0, 1, 2642), (1, 2, 1036)], [(0, 2, 1220), (0, 1, 2642), (1, 2, 1036)]) -/
#guard_msgs in
#eval compare (follow tight branchA) (follow tight branchB)

/-- info: some 18097 -/
#guard_msgs in
#eval (follow tight branchA).map (fun es => (encLayout es).length)

/-- info: some (3903, 4588, [[(2, [2, 5, 3, 4], [3, 2, 1, 6]), (0, [0], [1, 2, 3]), (1, [1], [1, 2, 6])]], 1) -/
#guard_msgs in
#eval do
  let l ← follow tight branchA
  let r ← follow tight branchB
  let x := (prefixSizes tight branchA).foldl max 0
  let y := (prefixSizes tight branchB).foldl max 0
  let prefixes := [(l,x),(r,y)]
  return (x,y,(compactFrontier 3903 prefixes).map details,(compactFrontier 5000 prefixes).length)

def defaultFork : Option Layout :=
  follow (seed (Forecast.Lookahead.Controls.root Forecast.Lookahead.Controls.defaultWeakInput))
    (Forecast.Lookahead.Controls.defaultWeakRoute.take 5)

def suffix (es : Layout) : Option (Nat × Option Bool) :=
  (follow es [(1,2),(0,1)]).map fun out => (bits (state out),elementary (state out))

theorem root_context_required :
    let good := seed (initial [([1],[[1]])])
    let bad := seed (initial [([1],[])])
    sameLayout good bad = true ∧ elementary (state good) = some true ∧ elementary (state bad) = some false := by
  decide +kernel

/-- info: some (false, 14523, 14745) -/
#guard_msgs in
#eval do
  let fork ← defaultFork
  let a ← followStep fork (1,4)
  let b ← followStep fork (4,5)
  return (sameLayout a b,bits (state a),bits (state b))

/-- info: (some (11, some true), some (11, some true)) -/
#guard_msgs in
#eval ((follow tight branchA).bind suffix,(follow tight branchB).bind suffix)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Controls
