import ResidualJointParityTripleRelativeNative
import ResidualJointParityTriplePeelNative
import ResidualContextGroundSeparatorPairRelaxationNative

/-! Use sound exterior refutations to skip phases and complete a relative three-port summary. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineScopedShortening (labels)
open LeafPeel (names retire)
open TripleProfile (Ports Model Reports pinned pinned_exact)
open TriplePeel (Packet)
open TernaryMixedRelation (Point Table points points_complete pointOf)

namespace Refutation
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation
  (refutes refutes_sound refutes_poly refutes_of_narrow_inconsistent binaryFrame)
end Refutation

set_option maxHeartbeats 1800000

def live (exterior : State) (p : Ports) : Table :=
  points.filter fun b => !(Refutation.refutes (pinned exterior p b))

def read (k : Nat) (local_ exterior : State) (p : Ports) : Reports :=
  (live exterior p).map fun b => (b,solveBlock k (pinned local_ p b))

def cells (r : Reports) (answer : Bool) : Table :=
  (r.filter fun b => b.2 == some answer).map Prod.fst

def summarize (k : Nat) (local_ exterior : State) (p : Ports) : Option State :=
  let r := read k local_ exterior p
  if TripleProfile.complete r then TripleRelative.build p (cells r true) (cells r false) else none

def offer (k : Nat) (s : State) (p : Ports) (ns : Scope) : Option Packet :=
  (summarize k (localState s ns) (retire s ns) p).map (ns,·)

def around (k : Nat) (s : State) (p : Ports) : Option Packet :=
  let choices := TriplePeel.sides s p
  if 2 ≤ choices.length then choices.findSome? (offer k s p) else none

def pick (k : Nat) (s : State) : Option Packet :=
  (TriplePeel.candidates (names s)).findSome? (around k s)

def step (k : Nat) (s : State) : State := (pick k s).elim s (TriplePeel.replace s)

def attempt (k : Nat) (s : State) : Option Bool :=
  let start := BatchRepair.expose s
  (pick k start).bind fun packet => PairPeel.attempt k (TriplePeel.replace start packet)

theorem live_iff (s : State) (p : Ports) (b : Point) :
    b ∈ live s p ↔ Refutation.refutes (pinned s p b) = false := by
  simp [live,points_complete]

theorem exterior_retained {s : State} {p : Ports} {a : Nat → Bool} (model : Model s a) :
    pointOf p a ∈ live s p := by
  apply (live_iff ..).mpr
  exact Bool.eq_false_iff.mpr fun no =>
    Refutation.refutes_sound no ((pinned_exact ..).mpr ⟨a,model,rfl⟩)

theorem report_exact (k : Nat) (local_ exterior : State) (p : Ports) (b : Point) (val : Bool) :
    b ∈ cells (read k local_ exterior p) val ↔
      b ∈ live exterior p ∧ solveBlock k (pinned local_ p b) = some val := by
  constructor
  · intro used
    obtain ⟨row,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,ans⟩ := List.mem_filter.mp seen
    obtain ⟨q,safe,rfl⟩ := List.mem_map.mp listed
    exact ⟨safe,beq_iff_eq.mp ans⟩
  · rintro ⟨safe,ans⟩
    exact List.mem_map.mpr ⟨(b,solveBlock k (pinned local_ p b)),
      List.mem_filter.mpr ⟨List.mem_map_of_mem safe,beq_iff_eq.mpr ans⟩,rfl⟩

theorem read_complete_iff (k : Nat) (local_ exterior : State) (p : Ports) :
    TripleProfile.complete (read k local_ exterior p) = true ↔
      ∀ b ∈ live exterior p,(solveBlock k (pinned local_ p b)).isSome = true := by
  simp only [TripleProfile.complete,read,List.all_eq_true,List.forall_mem_map]

theorem read_complete_of_bound {k : Nat} {local_ exterior : State} {p : Ports}
    (rows : local_.1.length ≤ k) (thin : ∀ r ∈ local_.2,r.length ≤ 2) :
    TripleProfile.complete (read k local_ exterior p) = true := by
  exact (read_complete_iff ..).mpr (fun b _ =>
    (TripleProfile.complete_exact ..).mp (TripleProfile.complete_of_local_bound rows thin) b)

theorem summarize_data {k : Nat} {local_ exterior : State} {p : Ports} {q : State}
    (found : summarize k local_ exterior p = some q) :
    TripleProfile.complete (read k local_ exterior p) = true ∧
      TripleRelative.build p (cells (read k local_ exterior p) true) (cells (read k local_ exterior p) false) =
        some q := by
  by_cases complete : TripleProfile.complete (read k local_ exterior p) = true
  · exact ⟨complete,by simpa [summarize,complete] using found⟩
  · simp [summarize,complete] at found

theorem summarize_domain {k : Nat} {local_ exterior : State} {p : Ports}
    (complete : TripleProfile.complete (read k local_ exterior p) = true) :
    (summarize k local_ exterior p).isSome = true ↔
      TripleRelative.HasCompletion (cells (read k local_ exterior p) true) (cells (read k local_ exterior p) false) := by
  simpa only [summarize,complete,ite_true,TripleRelative.build,Option.isSome_map] using
    TripleRelative.choose_domain (cells (read k local_ exterior p) true) (cells (read k local_ exterior p) false)

theorem summarize_exact {k : Nat} {local_ exterior : State} {p : Ports} {q : State}
    (found : summarize k local_ exterior p = some q) (a : Nat → Bool) (outside : Model exterior a) :
    Model q a ↔ ∃ b,Model local_ b ∧ pointOf p b = pointOf p a := by
  obtain ⟨complete,encoded⟩ := summarize_data found
  obtain ⟨c,_,rfl,yes,no⟩ := TripleRelative.build_fits encoded
  have safe := exterior_retained (p := p) outside
  obtain ⟨b,ans⟩ := Option.isSome_iff_exists.mp ((read_complete_iff ..).mp complete _ safe)
  rw [TripleRelative.encode_values,← pinned_exact]
  have correct : Satisfiable (pinned local_ p (pointOf p a)) ↔ b = true := (solve_block_exact ans).symm
  rw [correct]
  cases b
  · have off := no _ ((report_exact ..).mpr ⟨safe,ans⟩)
    simp [off]
  · have on := yes _ ((report_exact ..).mpr ⟨safe,ans⟩)
    simp [on]

theorem summarize_shape {k : Nat} {local_ exterior : State} {p : Ports} {q : State}
    (found : summarize k local_ exterior p = some q) :
    (∀ e ∈ q.1,e.vars ⊆ labels p) ∧ (∀ r ∈ q.2,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ labels p) := by
  obtain ⟨c,_,rfl,_⟩ := TripleRelative.build_fits (summarize_data found).2
  constructor
  · intro e used
    obtain ⟨rhs,_,rfl⟩ := List.mem_map.mp used
    exact fun _ h => h
  · intro r used
    obtain ⟨source,prior,rfl⟩ := List.mem_map.mp used
    refine ⟨by simpa only [List.length_map] using TernaryMixedRelation.output_width _ _ _ prior,?_⟩
    intro l hl
    obtain ⟨intern,_,rfl⟩ := List.mem_map.mp hl
    have belongs (i : TernaryMixedRelation.Coordinate) : TernaryMixedRelation.nameAt p i ∈ labels p := by
      fin_cases i <;> simp [TernaryMixedRelation.nameAt,labels]
    exact belongs intern.1

theorem pick_data {k : Nat} {s : State} {packet : Packet} (found : pick k s = some packet) :
    ∃ p ∈ TriplePeel.candidates (names s), ∃ ns ∈ TriplePeel.sides s p,∃ q,
      summarize k (localState s ns) (retire s ns) p = some q ∧ packet = (ns,q) := by
  obtain ⟨p,valid,selected⟩ := List.exists_of_findSome?_eq_some found
  dsimp only [around] at selected
  split at selected
  · obtain ⟨ns,listed,hit⟩ := List.exists_of_findSome?_eq_some selected
    obtain ⟨q,ready,shape⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨p,valid,ns,listed,q,ready,shape.symm⟩
  · contradiction

theorem picks_accepted_side {k : Nat} {s : State} {p : Ports} {ns : Scope} {summary : State}
    (valid : p ∈ TriplePeel.candidates (names s)) (many : 2 ≤ (TriplePeel.sides s p).length) (listed : ns ∈ TriplePeel.sides s p)
    (found : summarize k (localState s ns) (retire s ns) p = some summary) : (pick k s).isSome = true := by
  refine Option.isSome_iff_ne_none.mpr fun no => ?_
  have failure := (List.findSome?_eq_none_iff.mp no) p valid
  have empty : (TriplePeel.sides s p).findSome? (offer k s p) = none := by simpa [around,many] using failure
  have missed := (List.findSome?_eq_none_iff.mp empty) ns listed
  simp [offer,found] at missed

theorem replace_exact {k : Nat} {s : State} {packet : Packet} (found : pick k s = some packet) :
    Satisfiable (TriplePeel.replace s packet) ↔ Satisfiable s := by
  obtain ⟨p,_,ns,listed,q,read,rfl⟩ := pick_data found
  let meaning := TriplePeel.replace_project_if listed (fun a h => summarize_exact read a h)
  constructor
  · rintro ⟨a,proof⟩
    obtain ⟨b,_,model⟩ := (meaning a).mp proof
    exact ⟨b,model⟩
  · rintro ⟨a,proof⟩
    exact ⟨a,(meaning a).mpr ⟨a,fun _ _ => rfl,proof⟩⟩

theorem chosen_progress {k : Nat} {s : State} {out : Packet} (found : pick k s = some out) :
    (names (step k s)).length < (names s).length := by
  obtain ⟨p,valid,ns,listed,q,accepted,rfl⟩ := pick_data found
  obtain ⟨equations,clauses⟩ := summarize_shape accepted
  simpa only [step,found,Option.elim_some] using TriplePeel.replace_progress valid listed equations
    (fun r hr => (clauses r hr).2)

theorem attempt_exact {k : Nat} {s : State} {b : Bool} (hit : attempt k s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨packet,found,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (PairPeel.attempt_exact decided).trans ((replace_exact found).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext

