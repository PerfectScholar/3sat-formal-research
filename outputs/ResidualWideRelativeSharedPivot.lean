import ResidualWideRelativeEntryNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusNative
import ResidualBinaryLookaheadNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplitNative
import CslibFrontier.Algorithms.Lean.TwoSAT
import ResidualClosedComponentWords

/-! Split already observed tables by a single shared phase of the exterior. -/
namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open SameScopeTrim (Names value)
open Entry
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (assignment_fixes)

namespace Condition
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus
  (restrict restrict_ready restrict_model restrict_poly condition condition_exact condition_binary keep trimmed)
end Condition

namespace Narrow
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split
  (narrowRow narrowAnswer narrow_answer_exact narrow_answer_poly)
end Narrow

abbrev Pair := State × State

def readPhase (l : Literal Nat) (r : Exterior.Report) : Exterior.Report :=
  let feasible := r.2.1.filter (·.contains l)
  let accepting := feasible.filter (r.2.2.contains)
  let fixed := [l.1]
  (r.1.filter (fun v => !fixed.contains v),feasible.map (Condition.keep fixed),
    accepting.map (Condition.keep fixed))

def phase (batch : Exterior.Batch) (v : Nat) (b : Bool) : Exterior.Batch :=
  if batch.2.all (fun r => r.1.contains v) then
    (batch.1.restrictList [(v,b)],batch.2.map (readPhase (v,b)))
  else Condition.restrict batch [(v,b)]

def forPivot (batch : Exterior.Batch) (v : Nat) : Option Pair :=
  (Entry.assemble (phase batch v false)).bind fun left =>
    (Entry.assemble (phase batch v true)).map fun right => (left,right)

def names (batch : Exterior.Batch) : Names :=
  (batch.1.vars ++ batch.2.flatMap Prod.fst).dedup

def pick (batch : Exterior.Batch) : Option Pair :=
  (names batch).findSome? (forPivot batch)

def solveNarrow (s : State) : Option Bool :=
  if s.1.all Narrow.narrowRow && s.2.all AffineBinaryAbsorption.binary then
    some (Cslib.Algorithms.Lean.TwoSAT.solveNat (s.2 ++ PhaseJoin.AffineWidthTwo.asCNF s.1)).isSome
  else none

def summaryNames (s : State) : Names := (s.2.vars ++ XORSAT.labels s.1).dedup

def solveTiny (s : State) : Option Bool :=
  let ns := summaryNames s
  if ns.length ≤ 6 then
    some ((ClosedComponentSqueeze.assignments 6 ns).any (check s ns))
  else none

def solveBranch (rankCap : Nat) (s : State) : Option Bool :=
  (solveTiny s).orElse fun _ => (solveNarrow s).orElse fun _ => MixedSolver.attempt rankCap s

def fromPair (rankCap : Nat) (p : Pair) : Option Bool :=
  BinaryLookahead.combine (solveBranch rankCap p.1) (solveBranch rankCap p.2)

def decide (rankCap : Nat) (batch : Exterior.Batch) : Option Bool :=
  ((Entry.assemble batch).bind (solveBranch rankCap)).orElse fun _ =>
    (pick batch).bind (fromPair rankCap)

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (Exterior.collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1550000

private theorem single_safe (v : Nat) (b : Bool) :
    SemanticSupport.FloodClosure.collision [(v,b)] = false := by
  cases b <;> simp [SemanticSupport.FloodClosure.collision]

theorem read_phase_exact {base : CNF Nat} {r : Exterior.Report} {l : Literal Nat}
    (thin : ProjectedPins.Binary base)
    (table : ∀ p, p ∈ r.2.1 ↔ p ∈ ProjectedPins.projection base r.1)
    (live : l.1 ∈ r.1) :
    readPhase l r = Condition.trimmed (Condition.condition base [l]) [l.1] r := by
  have same : r.2.1.filter (·.contains l) =
      r.2.1.filter (ProjectedPins.viable (Condition.condition base [l])) := by
    apply List.filter_congr
    intro p present
    obtain ⟨a,baseModel,rfl⟩ := (ProjectedPins.projection_exact thin _ _).mp ((table p).mp present)
    apply Bool.eq_iff_iff.mpr
    have appears : l ∈ r.1.map (fun v => (v,a v)) ↔ a l.1 = l.2 := by
      constructor
      · intro given
        obtain ⟨v,_,eq⟩ := List.mem_map.mp given
        have name : v = l.1 := congrArg Prod.fst eq
        subst v
        exact congrArg Prod.snd eq
      · intro yes
        exact List.mem_map.mpr ⟨l.1,live,Prod.ext rfl yes⟩
    rw [List.contains_iff_mem,appears,ProjectedPins.viable_exact (Condition.condition_binary thin _)]
    constructor
    · intro yes
      refine ⟨a,(Condition.condition_exact ..).mpr ⟨baseModel,?_⟩,?_⟩
      · intro p used
        obtain rfl := List.mem_singleton.mp used
        exact yes
      · intro p used
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
        rfl
    · rintro ⟨w,model,pins⟩
      have agrees := pins (l.1,a l.1) (List.mem_map_of_mem live)
      exact agrees.symm.trans (((Condition.condition_exact ..).mp model).2 l List.mem_cons_self)
  simp only [readPhase,Condition.trimmed,same]

theorem phase_to_restriction {batch : Exterior.Batch} (ready : Exterior.Ready batch) (v : Nat) (b : Bool) :
    phase batch v b = Condition.restrict batch [(v,b)] := by
  by_cases test : batch.2.all (fun r => r.1.contains v) = true
  · simp only [phase,test,ite_true,Condition.restrict,List.map_cons,List.map_nil,Prod.mk.injEq,true_and]
    exact List.map_congr_left fun r used => read_phase_exact ready.1 (ready.2 r used).1
      (List.contains_iff_mem.mp (List.all_eq_true.mp test r used))
  · exact ite_eq_right test

theorem phase_ready {batch : Exterior.Batch} (ready : Exterior.Ready batch) (v : Nat) (b : Bool) :
    Exterior.Ready (phase batch v b) := by
  rw [phase_to_restriction ready]
  exact Condition.restrict_ready ready (single_safe v b)

theorem phase_exact {batch : Exterior.Batch} (ready : Exterior.Ready batch) (v : Nat) (b : Bool) :
    (∃ a, Exterior.Model (phase batch v b) a) ↔ ∃ a, Exterior.Model batch a ∧ a v = b := by
  rw [phase_to_restriction ready]
  have lifts := Condition.restrict_model ready (single_safe v b)
  constructor
  · rintro ⟨a,local_⟩
    exact ⟨_,(lifts a).mp local_,by simp [CNF.applyAssignList]⟩
  · rintro ⟨a,all,fixed⟩
    refine ⟨a,(lifts a).mpr ?_⟩
    have eq : CNF.applyAssignList [(v,b)] a = a :=
      assignment_fixes _ _ (by intro l hl; obtain rfl := List.mem_singleton.mp hl; exact fixed)
    rwa [eq]

theorem split_exact {batch : Exterior.Batch} (ready : Exterior.Ready batch) (v : Nat) :
    ((∃ a, Exterior.Model (phase batch v false) a) ∨
      (∃ a, Exterior.Model (phase batch v true) a)) ↔ ∃ a, Exterior.Model batch a := by
  rw [phase_exact ready,phase_exact ready]
  constructor
  · rintro (⟨a,model,_⟩ | ⟨a,model,_⟩) <;> exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    cases h : a v
    · exact Or.inl ⟨a,model,h⟩
    · exact Or.inr ⟨a,model,h⟩

theorem forPivot_data {batch : Exterior.Batch} {v : Nat} {p : Pair}
    (found : forPivot batch v = some p) :
    Entry.assemble (phase batch v false) = some p.1 ∧
    Entry.assemble (phase batch v true) = some p.2 := by
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r,hr,eq⟩ := Option.map_eq_some_iff.mp rest
  subst p
  exact ⟨hl,hr⟩

theorem forPivot_domain (batch : Exterior.Batch) (v : Nat) :
    (forPivot batch v).isSome = true ↔
      ∀ b, (Entry.assemble (phase batch v b)).isSome = true := by
  cases h₁ : Entry.assemble (phase batch v false) <;>
    cases h₂ : Entry.assemble (phase batch v true) <;>
    simp [forPivot,h₁,h₂,Bool.forall_bool]

theorem pick_domain (batch : Exterior.Batch) : (pick batch).isSome = true ↔
    ∃ v ∈ names batch,∀ b,(Entry.assemble (phase batch v b)).isSome = true := by
  constructor
  · intro ready
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp ready
    obtain ⟨v,used,valid⟩ := List.exists_of_findSome?_eq_some found
    exact ⟨v,used,(forPivot_domain ..).mp (by simp [valid])⟩
  · rintro ⟨v,used,valid⟩
    cases found : pick batch with
    | some p => rfl
    | none =>
      have failed := List.findSome?_eq_none_iff.mp found v used
      have worked := (forPivot_domain ..).mpr valid
      simp [failed] at worked

theorem names_count (batch : Exterior.Batch) :
    (names batch).length ≤ batch.1.vars.length + (batch.2.map fun r => r.1.length).sum := by
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_append,List.length_flatMap]

theorem pick_representation {batch : Exterior.Batch} (ready : Exterior.Ready batch) :
    (pick batch).isSome = true ↔
      ∃ v ∈ names batch, ∀ b, let branch := phase batch v b
        ∀ r ∈ branch.2, ∃ s, Scoped r.1 s ∧ ∀ a, branch.1.eval a = true →
          (Entry.Holds s a ↔ Exterior.stamp r.1 a ∈ r.2.2) := by
  rw [pick_domain]
  refine exists_congr fun v => and_congr_right fun _ => forall_congr' fun b => ?_
  exact Entry.assemble_domain _ (phase_ready ready v b)

private theorem combine_exact {l r : Option Bool} {P Q : Prop} {b : Bool}
    (left : ∀ x, l = some x → (x = true ↔ P))
    (right : ∀ x, r = some x → (x = true ↔ Q))
    (found : BinaryLookahead.combine l r = some b) : b = true ↔ P ∨ Q := by
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    simp [BinaryLookahead.combine] at left right found ⊢ <;> subst b <;> simp_all

theorem solve_narrow_eq (s : State) : solveNarrow s = Narrow.narrowAnswer s := by
  have same (f : CNF Nat) : (Cslib.Algorithms.Lean.TwoSAT.solveNat f).isSome = TwoSAT.solve f :=
    Bool.eq_iff_iff.mpr ((Cslib.Algorithms.Lean.TwoSAT.isSome_solveNat_iff f).trans
      (TwoSAT.solve_eq_true_iff_mem f).symm)
  simp only [solveNarrow,Narrow.narrowAnswer,same]

theorem solve_tiny_exact {s : State} {b : Bool}
    (hit : solveTiny s = some b) : b = true ↔ Satisfiable s := by
  let ns := summaryNames s
  by_cases fits : ns.length ≤ 6
  · have eq : (ClosedComponentSqueeze.assignments 6 ns).any (check s ns) = b := by
      simpa only [solveTiny,show (summaryNames s).length ≤ 6 from fits,ite_true,Option.some.injEq] using hit
    rw [← eq,List.any_eq_true]
    constructor
    · rintro ⟨w,_,model⟩
      exact ⟨value ns w,(check_exact ..).mp model⟩
    · rintro ⟨a,affine,binary⟩
      have reads {v : Nat} (used : v ∈ ns) : value ns (ns.map a) v = a v := by
        simp only [value,List.getElem?_map,List.getElem?_idxOf used,Option.map_some,Option.getD_some]
      refine ⟨ns.map a,?_,(check_exact ..).mpr ⟨?_,?_⟩⟩
      · rw [ClosedComponentSqueeze.assignments_of_fits fits,
          CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.mem_bitWords,List.length_map]
      · intro e he
        change (e.vars.map (value ns (ns.map a))).sum = e.rhs
        rw [List.map_congr_left (fun v hv => reads (List.mem_dedup.mpr
          (List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))))]
        exact affine e he
      · exact (CNF.eval_congr (fun v hv => reads (List.mem_dedup.mpr (List.mem_append_left _ hv)))).trans binary
  · simp only [solveTiny,ite_eq_right (show ¬ (summaryNames s).length ≤ 6 from fits),reduceCtorEq] at hit

theorem solve_branch_exact {s : State} {rankCap : Nat} {b : Bool}
    (hit : solveBranch rankCap s = some b) : b = true ↔ Satisfiable s := by
  cases tiny : solveTiny s with
  | some r =>
    have eq : r = b := by simpa only [solveBranch,tiny,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact solve_tiny_exact tiny
  | none =>
    cases early : solveNarrow s with
    | none => exact MixedSolver.attempt_exact (by simpa only [solveBranch,tiny,early,Option.orElse_none] using hit)
    | some r =>
      have eq : r = b := by simpa only [solveBranch,tiny,early,Option.orElse_none,Option.orElse_some,
        Option.some.injEq] using hit
      subst r
      exact Narrow.narrow_answer_exact ((solve_narrow_eq s).symm.trans early)

theorem solve_branch_preserves {s : State} {rankCap : Nat} {b : Bool}
    (before : MixedSolver.attempt rankCap s = some b) : solveBranch rankCap s = some b := by
  cases reply : solveBranch rankCap s with
  | none =>
    cases tiny : solveTiny s <;> cases narrow : solveNarrow s <;>
      simp only [solveBranch,tiny,narrow,Option.orElse_none,Option.orElse_some,before,reduceCtorEq] at reply
  | some r =>
    have eq := Bool.eq_iff_iff.mpr ((solve_branch_exact reply).trans (MixedSolver.attempt_exact before).symm)
    exact congrArg some eq

theorem from_pair_preserves {rankCap : Nat} {p : Pair} {b : Bool}
    (old : BinaryLookahead.combine (MixedSolver.attempt rankCap p.1)
      (MixedSolver.attempt rankCap p.2) = some b) : fromPair rankCap p = some b := by
  rcases l : MixedSolver.attempt rankCap p.1 with _ | (_ | _) <;>
    rcases r : MixedSolver.attempt rankCap p.2 with _ | (_ | _) <;>
    simp [l,r,BinaryLookahead.combine] at old <;> subst b <;>
    simp [fromPair,BinaryLookahead.combine,solve_branch_preserves (rankCap := rankCap),l,r]

theorem fromPair_exact {batch : Exterior.Batch} {v rankCap : Nat} {p : Pair} {b : Bool}
    (ready : Exterior.Ready batch) (pairing : forPivot batch v = some p)
    (found : fromPair rankCap p = some b) : b = true ↔ ∃ a,Exterior.Model batch a := by
  have assembled := forPivot_data pairing
  have branch (bit : Bool) {s : State} (compiled : Entry.assemble (phase batch v bit) = some s)
      (ans : Bool) (reply : solveBranch rankCap s = some ans) :
      ans = true ↔ ∃ a,Exterior.Model (phase batch v bit) a :=
    (solve_branch_exact reply).trans
      (exists_congr (Entry.assemble_exact (phase_ready ready v bit) compiled))
  exact (combine_exact (branch false assembled.1) (branch true assembled.2) found).trans
    (split_exact ready v)

theorem decide_exact {batch : Exterior.Batch} {rankCap : Nat} {b : Bool}
    (ready : Exterior.Ready batch) (found : decide rankCap batch = some b) :
    b = true ↔ ∃ a,Exterior.Model batch a := by
  cases direct : (Entry.assemble batch).bind (solveBranch rankCap) with
  | some value =>
    have same : value = b := by simpa [decide,direct] using found
    subst value
    obtain ⟨s,compiled,reply⟩ := Option.bind_eq_some_iff.mp direct
    exact (solve_branch_exact reply).trans (exists_congr (Entry.assemble_exact ready compiled))
  | none =>
    have branch : (pick batch).bind (fromPair rankCap) = some b := by simpa [decide,direct] using found
    obtain ⟨p,picked,reply⟩ := Option.bind_eq_some_iff.mp branch
    obtain ⟨v,_,checked⟩ := List.exists_of_findSome?_eq_some picked
    exact fromPair_exact ready checked reply

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (found : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,reply⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ready,relates⟩ := Exterior.collect_spec collected
  exact (decide_exact ready reply).trans relates

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (previous : Entry.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,observed,after⟩ := Option.bind_eq_some_iff.mp previous
  obtain ⟨s,compiled,reply⟩ := Option.bind_eq_some_iff.mp after
  have direct := solve_branch_preserves reply
  simp only [attempt,observed,Option.bind_some,decide,compiled,direct,Option.orElse_some]

end CanonicalResidual.WideRelativeCompletion.SharedPivot
