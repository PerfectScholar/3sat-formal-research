import ResidualBorrowedPairElimination
import ResidualBorrowedBoundedEliminationSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def pairs (f : Rows) : List (Nat × Nat) :=
  (pivots f).flatMap fun x => (pivots f).map fun y => (x,y)

def nextPair (f : Rows) : Option Rows :=
  (pairs f).findSome? fun p => attemptPair f p.1 p.2

def nextBlock (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => nextPair f

def blockStep (f : Rows) : Rows := (nextBlock f).getD f

def blockClose (f : Rows) : Rows := blockStep^[ (pivots f).length ] f

private theorem pair_mem {f : Rows} {x y : Nat} :
    (x,y) ∈ pairs f ↔ x ∈ f.vars ∧ y ∈ f.vars := by
  constructor
  · rintro h
    obtain ⟨a,ha,both⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp both
    cases eq
    exact ⟨by simpa [pivots] using ha,by simpa [pivots] using hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨x,by simpa [pivots] using hx,
      List.mem_map.mpr ⟨y,by simpa [pivots] using hy,rfl⟩⟩

theorem next_pair_none_exact (f : Rows) :
    nextPair f = none ↔ ∀ x ∈ f.vars, ∀ y ∈ f.vars, attemptPair f x y = none := by
  rw [nextPair,List.findSome?_eq_none_iff]
  constructor
  · intro none x hx y hy
    exact none (x,y) (pair_mem.mpr ⟨hx,hy⟩)
  · intro none p hp
    obtain ⟨hx,hy⟩ := pair_mem.mp hp
    exact none p.1 hx p.2 hy

theorem next_block_none_exact (f : Rows) :
    nextBlock f = none ↔ (∀ x ∈ f.vars, attempt f x = none) ∧
      (∀ x ∈ f.vars, ∀ y ∈ f.vars, attemptPair f x y = none) := by
  rw [← next_none_exact,← next_pair_none_exact]
  cases h : BoundedElimination.next f <;> simp [nextBlock,h]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]


private theorem next_pair_hit {f g : Rows} (hit : nextPair f = some g) :
    ∃ x y, attemptPair f x y = some g := by
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨p.1,p.2,found⟩

theorem block_step_invariants (f : Rows) :
    (blockStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockStep f).length ≤ f.length ∧
      (blockStep f).vars ⊆ f.vars ∧ (blockStep f = f ∨ narrow (blockStep f) = true) := by
  cases single : BoundedElimination.next f with
  | some g =>
    simpa [blockStep,nextBlock,single,BoundedElimination.step] using
      BoundedElimination.step_invariants f
  | none =>
    cases pair : nextPair f with
    | none => simp [blockStep,nextBlock,single,pair]
    | some g =>
      obtain ⟨x,y,hit⟩ := next_pair_hit pair
      obtain ⟨_,_,_,_,thin,count,eq⟩ := attempt_pair_details hit
      have scope : g.vars ⊆ f.vars := eq ▸ (pair_candidate_support f x y).1
      simpa [blockStep,nextBlock,single,pair] using
        (show (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ g.length ≤ f.length ∧
          g.vars ⊆ f.vars ∧ (g = f ∨ narrow g = true) from
          ⟨attempt_pair_ThreeSAT hit,count,scope,Or.inr thin⟩)

theorem block_step_descends {f g : Rows} (hit : nextBlock f = some g) :
    (blockStep f).numVars < f.numVars := by
  cases single : BoundedElimination.next f with
  | some prior =>
    simpa [blockStep,nextBlock,single,BoundedElimination.step] using
      BoundedElimination.step_descends single
  | none =>
    have pair : nextPair f = some g := by simpa [nextBlock,single] using hit
    obtain ⟨x,y,accepted⟩ := next_pair_hit pair
    obtain ⟨_,_,source,_,_,_,rfl⟩ := attempt_pair_details accepted
    obtain ⟨sub,absent,_⟩ := pair_candidate_support f x y
    have inclusion : (pairCandidate f x y).vars.toFinset ⊆ f.vars.toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hv))
    have strict : (pairCandidate f x y).vars.toFinset ⊂ f.vars.toFinset := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inclusion,?_⟩
      intro same
      exact absent (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr source))
    simpa only [blockStep,hit,Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (blockStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockStep^[k] f).length ≤ f.length ∧
      (blockStep^[k] f).vars ⊆ f.vars ∧ (blockStep^[k] f = f ∨ narrow (blockStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (blockStep f)
    obtain ⟨one,size,vars,width⟩ := block_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextBlock f = none) (k : Nat) : blockStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,blockStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextBlock (blockStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextBlock f with
    | none => exact hit
    | some g => have smaller := block_step_descends hit; omega
  | succ k ih =>
    cases hit : nextBlock f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := block_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)


theorem block_close_fixed (f : Rows) :
    (∀ x ∈ (blockClose f).vars, attempt (blockClose f) x = none) ∧
      (∀ x ∈ (blockClose f).vars, ∀ y ∈ (blockClose f).vars, attemptPair (blockClose f) x y = none) :=
  (next_block_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem block_close_exact (f : Rows) : blockClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := blockClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ blockClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (blockClose f).Satisfiable) ↔ (_ ∧ (blockClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (blockClose f) = true ↔ blockClose f ∈ ThreeSAT).trans
        (block_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (block_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ blockClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (blockClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]


def gateRows (x y a b c : Nat) : Rows :=
  [[(x,true),(y,true),(a,true)],[(x,false),(b,true),(c,true)],
    [(y,false),(b,true),(c,true)],[(x,false),(y,false),(a,false)],
    [(x,true),(b,false),(c,false)],[(y,true),(b,false),(c,false)]]

def stalled : Rows := gateRows 9 10 1 2 3 ++ gateRows 11 12 2 1 3

theorem single_fixed_control :
    BoundedElimination.next stalled = none ∧
      ∀ x ∈ [1,2,3,9,10,11,12], narrow (candidate stalled x) = false := by decide +kernel

theorem paired_progress_control :
    attemptPair stalled 9 10 = some (gateRows 11 12 2 1 3 ++
      [[(1,true),(2,true),(3,true)],[(2,false),(3,false),(1,false)]]) := by decide +kernel

theorem raw_decides_control : blockClose stalled = [] ∧ tryRaw 0 0 stalled = some true :=
  by decide +kernel

#print axioms next_pair_none_exact
#print axioms next_block_none_exact
#print axioms block_step_invariants
#print axioms block_step_descends
#print axioms iterate_invariants
#print axioms block_close_fixed
#print axioms block_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary
#print axioms single_fixed_control
#print axioms paired_progress_control
#print axioms raw_decides_control

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs
