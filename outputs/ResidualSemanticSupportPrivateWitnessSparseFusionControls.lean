import ResidualSemanticSupportPrivateWitnessSparseFusionNative
import ResidualSemanticSupportPrivateWitnessConnectorJoinControls
import ResidualNAEClosureFixtures

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Controls

open Cslib.Logic.PL
open TwoTerminal (Names)
open Join (Factor Board)

set_option maxHeartbeats 1700000
set_option maxRecDepth 18500

def diagonal (scope : Names) : Factor := (scope,[[],scope])

private theorem restrict_empty (scope : Names) : restrict scope [] = [] := by simp [restrict]

private theorem restrict_all {scope whole : Names} (inside : scope ⊆ whole) :
    restrict scope whole = scope := List.filter_eq_self.mpr (fun _ hv => List.contains_iff_mem.mpr (inside hv))

theorem diagonal_fragments {overlap visible scope : Names} (inside : overlap ⊆ scope)
    (live : overlap ≠ []) :
    fragments overlap visible (diagonal scope) = [([],[]),(overlap,restrict visible scope)] := by
  have owned : restrict visible scope ⊆ scope :=
    fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  change [(restrict overlap [],restrict (restrict visible scope) []),
    (restrict overlap scope,restrict (restrict visible scope) scope)].dedup = _
  rw [restrict_empty,restrict_empty,restrict_all inside,restrict_all owned]
  apply List.dedup_eq_self.mpr
  refine List.nodup_cons.mpr ⟨?_,by simp⟩
  intro bad
  exact live (congrArg Prod.fst (List.mem_singleton.mp bad).symm)

theorem two_diagonal_words {visible left right : Names}
    (live : shared (diagonal left) (diagonal right) ≠ []) :
    (fuse visible (diagonal left,diagonal right)).2.length ≤ 2 := by
  let key := shared (diagonal left) (diagonal right)
  have leftInside : key ⊆ left := fun _ h => (mem_shared.mp h).1
  have rightInside : key ⊆ right := fun _ h => (mem_shared.mp h).2
  have count := combine_count visible left (fragments key visible (diagonal left))
    (fragments key visible (diagonal right))
  rw [diagonal_fragments leftInside live,diagonal_fragments rightInside live] at count
  change (combine visible left (fragments key visible (diagonal left))
    (fragments key visible (diagonal right))).length ≤ 2
  rw [diagonal_fragments leftInside live,diagonal_fragments rightInside live]
  simpa [matchedCount,show key ≠ [] from live,Ne.symm (show key ≠ [] from live)] using count

def wideLeft (n : Nat) : Names := 0 :: List.range' 1 n
def wideRight (n : Nat) : Names := 0 :: List.range' (n+1) n
def exposed (n : Nat) : Names := List.range' 1 (2*n)

theorem unbounded_sparse_front (n : Nat) :
    let table := fuse (exposed n) (diagonal (wideLeft n),diagonal (wideRight n))
    table.1.length = 2*n ∧ table.2.length ≤ 2 := by
  have live : shared (diagonal (wideLeft n)) (diagonal (wideRight n)) ≠ [] := by
    have seen : 0 ∈ shared (diagonal (wideLeft n)) (diagonal (wideRight n)) :=
      mem_shared.mpr ⟨by simp [diagonal,wideLeft],by simp [diagonal,wideRight]⟩
    intro empty
    rw [empty] at seen
    exact List.not_mem_nil seen
  exact ⟨by simp [fuse,exposed],two_diagonal_words live⟩

def repeatedLeft : Factor := ([0,1,4],[[],[4],[0,1]])
def repeatedRight : Factor := ([0,2],[[],[0,2]])

theorem compress_before_pairs :
    let commonKey := shared repeatedLeft repeatedRight
    let l := fragments commonKey [1,2] repeatedLeft
    let r := fragments commonKey [1,2] repeatedRight
    (repeatedLeft.2.length * repeatedRight.2.length,l.length * r.length,matchedCount l r) =
      (6,4,2) := by decide +kernel

def wideRing (n : Nat) (odd : Bool) : Board :=
  let x := List.range' 0 n
  let y := List.range' n n
  let z := List.range' (2*n) n
  [diagonal (x ++ y),diagonal (y ++ z),
    if odd then (x ++ z,[x,z]) else diagonal (x ++ z)]

/-- info: true -/
#guard_msgs in
#eval Join.solve (wideRing 4 false) == none &&
  Join.solve (wideRing 4 true) == none &&
  solve (wideRing 4 false) == some true &&
  solve (wideRing 4 true) == some false

/-- info: true -/
#guard_msgs in
#eval let ts := wideRing 4 false
      let choices := (ts[0]!,ts[1]!)
      (offer ts choices).any (fun next => next.head!.1.length == 8 && next.head!.2.length == 2)

def densePair (n : Nat) : Pair :=
  ((wideLeft n,PairProjectionSupport.masks n (List.range' 1 n)),
   (wideRight n,PairProjectionSupport.masks n (List.range' (n+1) n)))

/-- info: true -/
#guard_msgs in
#eval let p := densePair 4
      let ts := [p.1,p.2,diagonal (exposed 4)]
      (fuse (boundary ts p) p).2.length == 256 && (offer ts p).isNone

/-- info: true -/
#guard_msgs in
#eval raw (Join.Controls.cycle false) == some true &&
  raw (Join.Controls.cycle true) == some false

private def onlyExpandingJoins (f : CNF Nat) : Bool :=
  let ts := run (Join.fromCNF f)
  let eligible := (Join.pairs ts).filter (fun p => p.1 != p.2 && !(shared p.1 p.2).isEmpty)
  !eligible.isEmpty && eligible.all
    (fun p => decide ((Join.encBoard ts).length < (Join.encBoard (replace ts p)).length))

/-- info: true -/
#guard_msgs in
#eval raw NAE.fano == none && raw (NAE.fano.drop 2) == none &&
  onlyExpandingJoins NAE.fano && onlyExpandingJoins (NAE.fano.drop 2)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Controls
