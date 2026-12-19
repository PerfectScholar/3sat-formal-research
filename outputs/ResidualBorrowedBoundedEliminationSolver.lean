import ResidualBorrowedBoundedElimination

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def pivots (f : Rows) : List Nat := f.vars.dedup

def next (f : Rows) : Option Rows := (pivots f).findSome? (attempt f)

def step (f : Rows) : Rows := (next f).getD f

def close (f : Rows) : Rows := step^[ (pivots f).length ] f

theorem next_none_exact (f : Rows) : next f = none ↔ ∀ v ∈ f.vars, attempt f v = none := by
  rw [next,List.findSome?_eq_none_iff]
  simp [pivots]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]

private theorem next_has_pivot {f g : Rows} (hit : next f = some g) :
    ∃ v, attempt f v = some g := by
  obtain ⟨_,v,_,_,h,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨v,h⟩

theorem step_invariants (f : Rows) :
    (step f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step f).length ≤ f.length ∧
      (step f).vars ⊆ f.vars ∧ (step f = f ∨ narrow (step f) = true) := by
  cases found : next f with
  | none => simp [step,found]
  | some g =>
    obtain ⟨v,attempted⟩ := next_has_pivot found
    obtain ⟨_,_,w,count,eq⟩ := attempt_details attempted
    have scope : g.vars ⊆ f.vars := eq ▸ (candidate_support f v).1
    simp only [step,found,Option.getD_some]
    exact ⟨attempt_threeSAT attempted,count,scope,Or.inr w⟩

theorem step_descends {f g : Rows} (hit : next f = some g) : (step f).numVars < f.numVars := by
  obtain ⟨v,attempted⟩ := next_has_pivot hit
  obtain ⟨_,source,_,_,rfl⟩ := attempt_details attempted
  obtain ⟨sub,absent⟩ := candidate_support f v
  have inclusion : (candidate f v).vars.toFinset ⊆ f.vars.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))
  have strict : (candidate f v).vars.toFinset ⊂ f.vars.toFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨inclusion,?_⟩
    intro same
    exact absent (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr source))
  simpa only [step,hit,Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (step^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step^[k] f).length ≤ f.length ∧
      (step^[k] f).vars ⊆ f.vars ∧ (step^[k] f = f ∨ narrow (step^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (step f)
    obtain ⟨one,size,vars,width⟩ := step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : next f = none) (k : Nat) : step^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,step,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    next (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : next f with
    | none => exact hit
    | some g => have smaller := step_descends hit; omega
  | succ k ih =>
    cases hit : next f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (f : Rows) : ∀ v ∈ (close f).vars, attempt (close f) v = none :=
  (next_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem close_exact (f : Rows) : close f ∈ ThreeSAT ↔ f ∈ ThreeSAT := (iterate_invariants _ _).1

def binaryReady (f : Rows) : Bool := f.all fun r => decide (r.length ≤ 2)

theorem binary_ready_exact (f : Rows) : binaryReady f = true ↔ ∀ r ∈ f,r.length ≤ 2 := by
  simp [binaryReady,List.all_eq_true]

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := close f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ close f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (close f).Satisfiable) ↔ (_ ∧ (close f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (close f) = true ↔ close f ∈ ThreeSAT).trans
        (close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ close f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (close f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]

def threeByThree : Rows :=
  [[(20,false),(30,true)],[(21,false),(30,true)],[(22,false),(30,true)],
    [(30,false),(24,false)],[(30,false),(25,false)],[(30,false),(26,false)]]

def alreadyShared : Rows :=
  [[(24,false),(20,false)],[(25,false),(21,false)],[(26,false),(22,false)]]

theorem two_by_two_pays_for_projection :
    attempt twoEntrancesTwoExits 30 =
      some [[(20,false),(22,false)],[(20,false),(23,false)],[(21,false),(22,false)],[(21,false),(23,false)]] :=
  by decide +kernel

theorem isolated_three_by_three_grows :
    (candidate threeByThree 30).length = 9 ∧ attempt threeByThree 30 = none := by decide +kernel

theorem sharing_makes_three_by_three_fit :
    ((attempt (threeByThree ++ alreadyShared) 30).map List.length) = some 9 := by decide +kernel

def unlocksAfterStep : Rows :=
  [[(9,true),(10,true),(11,true)],[(9,false),(12,true),(13,true)]]

theorem rescan_enables_previously_wide_pivot :
    attempt unlocksAfterStep 9 = none ∧ next unlocksAfterStep = some [[(9,false),(12,true),(13,true)]] ∧
    attempt (step unlocksAfterStep) 9 = some [] ∧ close unlocksAfterStep = [] := by decide +kernel

theorem raw_entry_rejects_pinned_pair :
    tryRaw 0 0 (twoEntrancesTwoExits ++ [[(20,true)],[(22,true)]]) = some false := by decide +kernel

#print axioms step_invariants
#print axioms step_descends
#print axioms iterate_invariants
#print axioms close_fixed
#print axioms close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary
#print axioms two_by_two_pays_for_projection
#print axioms isolated_three_by_three_grows
#print axioms sharing_makes_three_by_three_fit
#print axioms rescan_enables_previously_wide_pivot
#print axioms raw_entry_rejects_pinned_pair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination
