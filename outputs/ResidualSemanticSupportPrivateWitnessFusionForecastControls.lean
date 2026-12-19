import ResidualSemanticSupportPrivateWitnessFusionForecastEntry
import ResidualSemanticSupportPrivateWitnessFusionTaggedControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Controls

open Join (encNames)
open TwoTerminal (Names)
open Turing.MultiTapeTM

set_option maxHeartbeats 2350000
set_option maxRecDepth 19500

def repeatingWitness : Sparse.Pair :=
  (([1,2],[[2],[1,2]]),([1,1000],[[1000],[1,1000]]))

def rejectedWitness : Sparse.Pair :=
  (([1,2],[[2]]),([1,1000],[[1,1000]]))

def visible : Names := [2,1000]

theorem hidden_witnesses_share_a_row :
    let common := Sparse.shared repeatingWitness.1 repeatingWitness.2
    Sparse.matchedCount (Sparse.fragments common visible repeatingWitness.1)
      (Sparse.fragments common visible repeatingWitness.2) = 2 ∧
    (Sparse.fuse visible repeatingWitness).2 = [[2,1000]] ∧
    tableMass visible repeatingWitness = (encList encNames [[2,1000]]).length := by
  decide +kernel

theorem hidden_witness_mismatch :
    (Sparse.fuse visible rejectedWitness).2 = [] ∧ tableMass visible rejectedWitness = 0 := by
  decide +kernel

def full : State := initial Peak.Controls.full
def cap : Nat := 2 * bits full
def stalled : State := Tagged.advance cap full

private def apartCheck (p q : Job) : Bool :=
  (q.1.2 != p.1.2) && ((q.1.2 != p.2.2) && ((q.2.2 != p.1.2) && (q.2.2 != p.2.2)))

def fullPairPrices (ts : State) : List (Nat × Nat × Nat × Nat × Nat) :=
  (offers ts).flatMap fun p => ((offers ts).filter (apartCheck p)).map fun q =>
    (p.1.2,p.2.2,q.1.2,q.2.2,batchScore ts [p,q])

def candidatePrices (ts : State) : List (Nat × Nat × Nat) :=
  (prices ts).map fun (p,n) => (p.1.2,p.2.2,n)

/-- info: (8390, 7860, [(0, 2, 8209), (0, 4, 5853), (0, 6, 8889), (2, 4, 7373), (2, 6, 11529), (4, 6, 9017)]) -/
#guard_msgs in
#eval (cap,bits stalled,candidatePrices stalled)

/-- info: [(0, 2, 4, 6, 9366), (0, 4, 2, 6, 9522), (0, 6, 2, 4, 8402), (2, 4, 0, 6, 8402), (2, 6, 0, 4, 9522), (4, 6, 0, 2, 9366)] -/
#guard_msgs in
#eval fullPairPrices stalled

/-- info: true -/
#guard_msgs in
#eval ((offers stalled).all fun p => (offers stalled).any (apartCheck p))

/-- info: some [0, 4] -/
#guard_msgs in
#eval (plan cap stalled).map jobKeys

/-- info: [(4195, 7, none), (7860, 4, none), (5853, 3, none), (970, 2, some false), (7, 1, some false)] -/
#guard_msgs in
#eval (List.range 5).map fun i =>
  let ts := (advance cap)^[i] full
  (bits ts,ts.length,Join.solve (eraseKeys ts))
/-- info: (some false, some true) -/
#guard_msgs in
#eval (raw NAE.fano,raw (NAE.fano.drop 2))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Controls
