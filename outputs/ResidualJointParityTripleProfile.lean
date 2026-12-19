import ResidualJointParityPairPeelNative
import ResidualTernaryMixedGroupsNative

/-! Read the exact extension table of a mixed three-name interface and compile it when possible. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineScopedShortening (labels)
open TernaryMixedRelation (Point Table points points_complete pointOf mode output output_exact relabelRows
  relabelRows_exact)

abbrev Ports := AffineScopedShortening.Scope
abbrev Reports := List (Point × Option Bool)

set_option maxHeartbeats 1400000

namespace Grounding
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround (rewrite rewrite_exact rewrite_binary rewrite_poly)
end Grounding

def pins (p : Ports) (b : Point) : Clause Nat :=
  [(p.1,b.1),(p.2.1,b.2.1),(p.2.2,b.2.2)]

def pinned (s : State) (p : Ports) (b : Point) : State := Grounding.rewrite s (pins p b)

def observe (k : Nat) (s : State) (p : Ports) : Reports :=
  points.map fun b => (b,solveBlock k (pinned s p b))

def complete (r : Reports) : Bool := r.all fun b => b.2.isSome

def admitted (r : Reports) : Table := (r.filter fun b => b.2 == some true).map Prod.fst

def encode (p : Ports) (t : Table) (c : Option Bool) : State :=
  (c.toList.map (fun b => ⟨labels p,b⟩),relabelRows p (output t c))

def compile (p : Ports) (t : Table) : Option State := (mode t).map (encode p t)

def summarize (k : Nat) (s : State) (p : Ports) : Option State :=
  let r := observe k s p
  if complete r then compile p (admitted r) else none

def Model (s : State) (a : Nat → Bool) : Prop := s.1.Holds a ∧ s.2.eval a = true

theorem pinned_exact (s : State) (p : Ports) (b : Point) :
    Satisfiable (pinned s p b) ↔ ∃ a, Model s a ∧ pointOf p a = b := by
  apply exists_congr
  intro a
  rcases b with ⟨x,y,z⟩
  change (Grounding.rewrite s (pins p (x,y,z))).1.Holds a ∧
    (Grounding.rewrite s (pins p (x,y,z))).2.eval a = true ↔ _
  rw [Grounding.rewrite_exact]
  simp only [pins,List.forall_mem_cons,List.forall_mem_nil,and_true,Model,pointOf,Prod.mk.injEq]
  tauto

theorem lookup_exact (k : Nat) (s : State) (p : Ports) (b : Point) :
    (admitted (observe k s p)).contains b = true ↔ solveBlock k (pinned s p b) = some true := by
  rw [List.contains_iff_mem]
  constructor
  · intro used
    obtain ⟨r,where_,rfl⟩ := List.mem_map.mp used
    obtain ⟨inReports,good⟩ := List.mem_filter.mp where_
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp inReports
    exact beq_iff_eq.mp good
  · intro yes
    refine List.mem_map.mpr ⟨(b,solveBlock k (pinned s p b)),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact List.mem_map_of_mem (points_complete b)
    · simpa only [beq_iff_eq] using yes

theorem complete_exact (k : Nat) (s : State) (p : Ports) :
    complete (observe k s p) = true ↔ ∀ b,(solveBlock k (pinned s p b)).isSome = true := by
  simp only [complete,List.all_eq_true,observe,List.forall_mem_map]
  exact ⟨fun yes b => yes b (points_complete b),fun yes b _ => yes b⟩

theorem complete_of_local_bound {k : Nat} {s : State} {p : Ports}
    (rows : s.1.length ≤ k) (binary : ∀ r ∈ s.2,r.length ≤ 2) : complete (observe k s p) = true := by
  apply (complete_exact ..).mpr
  intro b
  have same : (pinned s p b).1.length = s.1.length := by
    simp [pinned,Grounding.rewrite]
  exact solve_block_total (by simpa only [same] using rows) (Grounding.rewrite_binary binary (pins p b))

theorem admitted_exact {k : Nat} {s : State} {p : Ports}
    (known : complete (observe k s p) = true) (b : Point) :
    (admitted (observe k s p)).contains b = true ↔ Satisfiable (pinned s p b) := by
  obtain ⟨value,reply⟩ := Option.isSome_iff_exists.mp ((complete_exact ..).mp known b)
  rw [lookup_exact,reply,Option.some.injEq]
  exact solve_block_exact reply

theorem compile_exact {p : Ports} {t : Table} {q : State}
    (found : compile p t = some q) (a : Nat → Bool) :
    Model q a ↔ t.contains (pointOf p a) = true := by
  obtain ⟨c,classified,rfl⟩ := Option.map_eq_some_iff.mp found
  have holds (v : Bool) : (⟨labels p,v⟩ : AffineEquation Nat).Holds a ↔
      TernaryMixedRelation.parity (pointOf p a) = v := by
    simp [AffineEquation.Holds,labels,TernaryMixedRelation.parity,pointOf,Bool.add_eq_xor]
  simpa only [Model,encode,AffineSystem.Holds,List.forall_mem_map,relabelRows_exact,holds] using
    (output_exact classified (pointOf p a)).symm

private theorem label_at (p : Ports) (i : TernaryMixedRelation.Coordinate) :
    TernaryMixedRelation.nameAt p i ∈ labels p := by
  fin_cases i <;> simp [TernaryMixedRelation.nameAt,labels]

theorem compile_shape {p : Ports} {t : Table} {q : State} (found : compile p t = some q) :
    q.1.length ≤ 1 ∧ (∀ e ∈ q.1,e.vars = labels p) ∧
      ∀ r ∈ q.2,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ labels p := by
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨by cases c <;> simp [encode],?_,?_⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro r used
    obtain ⟨source,prior,rfl⟩ := List.mem_map.mp used
    refine ⟨by simpa only [List.length_map] using TernaryMixedRelation.output_width t c source prior,?_⟩
    intro l hl
    obtain ⟨local_,_,rfl⟩ := List.mem_map.mp hl
    exact label_at p local_.1

theorem summarize_data {k : Nat} {s : State} {p : Ports} {q : State} (found : summarize k s p = some q) :
    complete (observe k s p) = true ∧ compile p (admitted (observe k s p)) = some q := by
  by_cases known : complete (observe k s p) = true
  · exact ⟨known,by simpa [summarize,known] using found⟩
  · simp [summarize,known] at found

theorem summarize_exact {k : Nat} {s : State} {p : Ports} {q : State} (found : summarize k s p = some q)
    (a : Nat → Bool) : Model q a ↔ ∃ b,Model s b ∧ pointOf p b = pointOf p a := by
  obtain ⟨complete,summary⟩ := summarize_data found
  exact (compile_exact summary a).trans ((admitted_exact complete _).trans (pinned_exact ..))

theorem summarize_domain {k : Nat} {s : State} {p : Ports}
    (known : complete (observe k s p) = true) :
    (summarize k s p).isSome = true ↔ TernaryMixedRelation.Representable (admitted (observe k s p)).contains := by
  rw [summarize,ite_eq_left known]
  exact (show ((mode _).map _).isSome = true ↔ _ from by
    rw [Option.isSome_map,TernaryMixedRelation.mode_domain])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile

