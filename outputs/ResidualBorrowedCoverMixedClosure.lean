import ResidualBorrowedCoverMixedModesNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1700000

abbrev ClosureState := Bool × (Query × List Query)

def baseFor (q : Query) : Rows := compileModes q.1 (admitted q)

def normalize (q : Query) : Query := (q.1.dedup,q.2)

def nextBoard (q : Query) (plan : List Entry) (o : Oracle) : Query :=
  normalize (reducedQuery q plan o)

def advanceBoard (q : Query) : Query := nextBoard q (admitted q) (build (baseFor q))

def initial (q : Query) : ClosureState := (false,(q,[]))

def tick (s : ClosureState) : ClosureState :=
  if s.1 then s
  else
    let q := s.2.1
    let plan := admitted q
    if plan.isEmpty then s
    else
      let oracle := build (compileModes q.1 plan)
      if oracle.1 then (true,s.2)
      else (false,(nextBoard q plan oracle,q :: s.2.2))

def rank (s : ClosureState) : Nat := if s.1 then 0 else s.2.1.2.1.length + 1

def rounds (q : Query) : Nat := q.2.1.length + 1

def closed (q : Query) : ClosureState := tick^[rounds q] (initial q)

def Feasible (q : Query) : Prop :=
  ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs

def Answer (q : Query) (vs : List Nat) : Prop :=
  ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧
    ∀ v, v ∈ xs.map Prod.fst ↔ v ∈ vs

def Valid (q : Query) : Prop :=
  q.2.1.Nodup ∧ InScope (q.2.1.map rowKey) q.2.2

theorem normalize_safe {q : Query} {xs : List Job} : Safe (normalize q).1 xs ↔ Safe q.1 xs := by
  have exactClash (a b : Nat) : clash (normalize q).1 a b = clash q.1 a b := by
    apply Bool.eq_iff_iff.mpr
    simp only [normalize,clash,Bool.or_eq_true,List.contains_iff_mem,List.mem_dedup]
  simp only [Safe,exactClash]

theorem next_rows_sublist (q : Query) (plan : List Entry) (o : Oracle) :
    (nextBoard q plan o).2.1.Sublist q.2.1 := List.filter_sublist

theorem next_jobs_sublist (q : Query) (plan : List Entry) (o : Oracle) :
    (nextBoard q plan o).2.2.Sublist q.2.2 := by
  unfold nextBoard normalize reducedQuery interfaceFor restrictOutside exterior localJobs
  exact List.filter_sublist.trans List.filter_sublist

private theorem outside_keys (q : Query) (plan : List Entry) :
    localLeft q.2.1 (outsideRows q plan) = (outsideRows q plan).map rowKey := by
  unfold localLeft
  congr 1
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  exact List.contains_iff_mem.trans (by simp [outsideRows,hr])

theorem valid_child {q : Query} (valid : Valid q) (plan : List Entry) (o : Oracle) :
    Valid (nextBoard q plan o) := by
  refine ⟨(next_rows_sublist q plan o).nodup valid.1,?_⟩
  intro j hj
  have scope : InScope (localLeft q.2.1 (outsideRows q plan)) (exterior q plan) :=
    local_scope valid.2
  rw [outside_keys] at scope
  exact scope j (interface_sub hj)

theorem admitted_removes_row {q : Query} (has : (admitted q).isEmpty = false) :
    (advanceBoard q).2.1.length < q.2.1.length := by
  have notEmpty : admitted q ≠ [] := by
    intro no
    simp [no] at has
  obtain ⟨e,he⟩ : ∃ e, e ∈ admitted q := by
    cases h : admitted q with
    | nil => exact (notEmpty h).elim
    | cons e tail => exact ⟨e,List.mem_cons_self⟩
  obtain ⟨available,_⟩ := List.mem_filter.mp he
  obtain ⟨g,hg,eg⟩ := List.mem_map.mp available
  obtain ⟨r,hr,label⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
  have there : (lookup (resourceLabels q) r) ∈ (admitted q).map Prod.fst := by
    have same := congrArg Prod.fst eg
    change g = e.1 at same
    exact (label.trans same).symm ▸ List.mem_map_of_mem he
  have gone : r ∉ outsideRows q (admitted q) := by
    simp [outsideRows,there]
  apply Nat.lt_of_not_ge
  intro h
  have eq := (next_rows_sublist q (admitted q) (build (baseFor q))).eq_of_length_le h
  have stated : outsideRows q (admitted q) = q.2.1 := eq
  exact gone (stated.symm ▸ hr)

theorem tick_strict_if_changed {s : ClosureState} (changed : tick s ≠ s) :
    rank (tick s) < rank s := by
  by_cases dead : s.1 = true
  · exact (changed (by simp [tick,dead])).elim
  have live := Bool.eq_false_of_not_eq_true dead
  by_cases empty : (admitted s.2.1).isEmpty = true
  · exact (changed (by simp [tick,live,empty])).elim
  by_cases bad : (build (baseFor s.2.1)).1 = true
  · have out : tick s = (true,s.2) := by simp [tick,live,empty,show (build (compileModes s.2.1.1 (admitted s.2.1))).1 = true from bad]
    rw [out]
    simp [rank,live]
  · have out : tick s = (false,(advanceBoard s.2.1,s.2.1 :: s.2.2)) := by
      have bit : (build (compileModes s.2.1.1 (admitted s.2.1))).1 = false := Bool.eq_false_of_not_eq_true bad
      simp [tick,live,empty,bit,advanceBoard,baseFor]
    rw [out]
    have strict := admitted_removes_row (q := s.2.1) (Bool.eq_false_of_not_eq_true empty)
    simpa [rank,live] using strict

theorem fixed_after_rank (s : ClosureState) (n : Nat) (enough : rank s ≤ n) :
    tick (tick^[n] s) = tick^[n] s := by
  induction n generalizing s with
  | zero =>
    by_contra differs
    have shrink := tick_strict_if_changed (s := s) (by simpa using differs)
    omega
  | succ n ih =>
    by_cases same : tick s = s
    · rwa [Function.iterate_fixed same]
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have shrink := tick_strict_if_changed same; omega)

theorem closure_fixed (q : Query) : tick (closed q) = closed q :=
  fixed_after_rank _ _ (by simp [rank,rounds,initial])

theorem conflict_refutes {q : Query} (valid : Valid q) (bad : (build (baseFor q)).1 = true) :
    ¬ Feasible q := by
  rintro ⟨xs,full,safe⟩
  obtain ⟨_,_,a,model,_⟩ := whole_restricts_to_outside valid.1 valid.2 full safe
  exact (conflict_exact (compile_modes_width _ _)).mp bad ⟨a,model⟩

theorem feasible_descends {q : Query} (valid : Valid q) (alive : (build (baseFor q)).1 = false) :
    Feasible q ↔ Feasible (advanceBoard q) := by
  constructor
  · rintro ⟨xs,full,safe⟩
    have current := whole_restricts_to_outside valid.1 valid.2 full safe
    have transfer := (interface_exact alive).mpr current
    exact ⟨_,transfer.1,normalize_safe.mpr transfer.2⟩
  · rintro ⟨ys,full,safe⟩
    obtain ⟨big,extSafe,a,model,pins⟩ := (interface_exact alive).mp ⟨full,normalize_safe.mp safe⟩
    obtain ⟨xs,full,safe,_⟩ := selected_outside_extends valid.1 valid.2 big extSafe model pins
    exact ⟨xs,full,safe⟩

def replay (vs : List Nat) (q : Query) : List Nat :=
  let lifted := recoverNames q (admitted q) (baseFor q) vs
  (q.2.2.map Prod.fst).filter lifted.contains

theorem replay_names_sublist (vs : List Nat) (q : Query) :
    (replay vs q).Sublist (q.2.2.map Prod.fst) := List.filter_sublist

private theorem exact_recovery_pins {q : Query} {ys : List Job} {vs : List Nat}
    (members : ∀ n, n ∈ ys.map Prod.fst ↔ n ∈ vs) {l : Literal Nat} :
    l ∈ recoveryPins q (admitted q) vs ↔ l ∈ ys.flatMap (fun j => nameMask q.1 (admitted q) j.1) := by
  simp only [recoveryPins,List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,mode⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((members v).mpr hv)
    exact ⟨j,hj,mode⟩
  · rintro ⟨j,hj,mode⟩
    exact ⟨j.1,(members j.1).mp (List.mem_map_of_mem hj),mode⟩

theorem replay_correct {q : Query} (valid : Valid q) (alive : (build (baseFor q)).1 = false)
    {vs : List Nat} (answer : Answer (advanceBoard q) vs) : Answer q (replay vs q) := by
  obtain ⟨ys,full,safe,members⟩ := answer
  obtain ⟨big,extSafe,b,known,pins⟩ := (interface_exact alive).mp ⟨full,normalize_safe.mp safe⟩
  let slot := recoveryPins q (admitted q) vs
  let f := baseFor q ++ modePinUnits slot
  have widths : ∀ c ∈ f, c.length ≤ 2 := by
    intro c hc
    rcases List.mem_append.mp hc with before | added
    · exact compile_modes_width _ _ _ before
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp added
      change 1 ≤ 2
      decide
  have can : f.Satisfiable := by
    refine ⟨b,?_⟩
    unfold f
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨known,(CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.units_exact ..).mpr
      (fun l used => pins l ((exact_recovery_pins members).mp used))⟩
  have decoded := TwoSAT.eval_assignment_of_satisfiable widths can
  unfold f at decoded
  rw [CNF.eval_append,Bool.and_eq_true] at decoded
  have chosen : admitPins (TwoSAT.assignment f) (ys.flatMap fun j => nameMask q.1 (admitted q) j.1) :=
    fun l hl => (CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.units_exact ..).mp
      decoded.2 l ((exact_recovery_pins members).mpr hl)
  obtain ⟨xs,all,safe,same⟩ := selected_outside_extends valid.1 valid.2 big extSafe decoded.1 chosen
  refine ⟨xs,all,safe,?_⟩
  have recovered (n : Nat) : n ∈ xs.map Prod.fst ↔ n ∈ recoverNames q (admitted q) (baseFor q) vs := by
    simp only [recoverNames,List.mem_append,List.mem_map,same]
    constructor
    · rintro ⟨j,(a | a),rfl⟩
      · exact Or.inl ((members j.1).mp (List.mem_map_of_mem a))
      · exact Or.inr ⟨j,a,rfl⟩
    · rintro (seen | ⟨j,seen,rfl⟩)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((members n).mpr seen)
        exact ⟨j,Or.inl hj,rfl⟩
      · exact ⟨j,Or.inr seen,rfl⟩
  intro n
  constructor
  · intro used
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp used
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,all.available hj,eq⟩,
      List.contains_iff_mem.mpr ((recovered n).mp used)⟩
  · intro used
    exact (recovered n).mpr (List.contains_iff_mem.mp (List.mem_filter.mp used).2)

inductive Trace (root : Query) : Query → List Query → Prop
  | start : Valid root → Trace root root []
  | push {q : Query} {t : List Query} (prior : Trace root q t) (alive : (build (baseFor q)).1 = false) :
      Trace root (advanceBoard q) (q::t)

theorem Trace.valid {root q : Query} {t : List Query} (trace : Trace root q t) : Valid q := by
  induction trace with
  | start valid => exact valid
  | push _ _ ih => exact valid_child ih _ _

theorem Trace.equiv {root q : Query} {t : List Query} (trace : Trace root q t) :
    Feasible root ↔ Feasible q := by
  induction trace with
  | start _ => rfl
  | push past alive ih => exact ih.trans (feasible_descends past.valid alive)

theorem Trace.reconstruct {root q : Query} {t : List Query} (trace : Trace root q t)
    {vs : List Nat} (answer : Answer q vs) : Answer root (t.foldl replay vs) := by
  induction trace generalizing vs with
  | start _ => exact answer
  | push past alive ih =>
    exact ih (replay_correct past.valid alive answer)

def TraceState (root : Query) (s : ClosureState) : Prop :=
  (s.1 = false ∧ Trace root s.2.1 s.2.2) ∨ (s.1 = true ∧ ¬ Feasible root)

theorem trace_tick {root : Query} {s : ClosureState} (invariant : TraceState root s) :
    TraceState root (tick s) := by
  rcases invariant with ⟨live,past⟩ | ⟨dead,no⟩
  · unfold tick
    simp only [live,Bool.false_eq_true,ite_false]
    split
    next => exact Or.inl ⟨live,past⟩
    next =>
      split
      next bad => exact Or.inr ⟨rfl,fun existsModel =>
        conflict_refutes past.valid bad (past.equiv.mp existsModel)⟩
      next ok => exact Or.inl ⟨rfl,Trace.push past (Bool.eq_false_of_not_eq_true ok)⟩
  · unfold tick
    simp only [dead,ite_true]
    exact Or.inr ⟨dead,no⟩

theorem trace_closed {q : Query} (valid : Valid q) : TraceState q (closed q) := by
  have atEvery (i : Nat) : TraceState q (tick^[i] (initial q)) := by
    induction i with
    | zero => exact Or.inl ⟨rfl,Trace.start valid⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact trace_tick ih
  exact atEvery (rounds q)

#print axioms closure_fixed
#print axioms admitted_removes_row
#print axioms feasible_descends
#print axioms replay_correct
#print axioms Trace.equiv
#print axioms Trace.reconstruct
#print axioms trace_closed

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure
