import ResidualBorrowedBoundedEliminationNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def wideRows (f : CNF Nat) : CNF Nat := f.filter fun r => decide (2 < r.length)

def wideCount (f : CNF Nat) : Nat := (wideRows f).length

def project (f : CNF Nat) (v : Nat) : CNF Nat := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate f v).dedup

def offer (f : CNF Nat) (v : Nat) : Option (CNF Nat) :=
  if CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow f && f.vars.contains v then
    let g := project f v
    if CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow g && decide (wideCount g < wideCount f) then some g else none
  else none

def next (f : CNF Nat) : Option (CNF Nat) := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.pivots f).findSome? (offer f)

def step (f : CNF Nat) : CNF Nat := (next f).getD f

def close (f : CNF Nat) : CNF Nat := step^[wideCount f] f

private theorem project_membership (f : CNF Nat) (v : Nat) :
    (project f v).vars ⊆ f.vars ∧ v ∉ (project f v).vars := by
  have dst : (project f v).vars ⊆ (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate f v).vars := by
    intro x seen
    obtain ⟨r,hr,t,used⟩ := CNF.mem_vars.mp seen
    exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,t,used⟩
  have source := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate_support f v
  exact ⟨fun _ used => source.1 (dst used),fun used => source.2 (dst used)⟩

theorem project_eval_exact (f : CNF Nat) (v : Nat) (a : Nat → Bool) :
    (project f v).eval a = true ↔ ∃ b : Bool, f.eval (Function.update a v b) = true := by
  have same : (project f v).eval a = true ↔ (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate f v).eval a = true := by
    simp only [CNF.eval_eq_true_iff,project,List.mem_dedup]
  exact same.trans (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate_exact f v a)

theorem offer_spec {f g : CNF Nat} {v : Nat} (hit : offer f v = some g) :
    CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow g = true ∧ g.Nodup ∧
      g.vars ⊆ f.vars ∧ v ∉ g.vars ∧ wideCount g < wideCount f ∧ (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) := by
  unfold offer at hit
  split at hit
  next start =>
    dsimp only at hit
    split at hit
    next success =>
      obtain rfl := (Option.some.inj hit).symm
      obtain ⟨thin,less⟩ := Bool.and_eq_true_iff.mp success
      obtain ⟨sub,absent⟩ := project_membership f v
      refine ⟨thin,List.nodup_dedup _,sub,absent,of_decide_eq_true less,?_⟩
      change ((∀ r ∈ project f v, r.length ≤ 3) ∧ (project f v).Satisfiable) ↔
        ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
      have orig := (Bool.and_eq_true_iff.mp start).1
      rw [and_iff_right ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact _).mp thin),
        and_iff_right ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact _).mp orig)]
      constructor
      · rintro ⟨a,holds⟩
        obtain ⟨b,model⟩ := (project_eval_exact f v a).mp holds
        exact ⟨_,model⟩
      · rintro ⟨a,holds⟩
        refine ⟨a,(project_eval_exact f v a).mpr ⟨a v,?_⟩⟩
        rwa [Function.update_eq_self_iff.mpr rfl]
    next => cases hit
  next => cases hit

private theorem next_has_offer {f g : CNF Nat} (hit : next f = some g) :
    ∃ v, offer f v = some g := by
  obtain ⟨_,v,_,_,used,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨v,used⟩

theorem step_spec (f : CNF Nat) :
    (step f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step f).vars ⊆ f.vars ∧
      (step f = f ∨ (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow (step f) = true ∧ (step f).Nodup ∧ wideCount (step f) < wideCount f)) := by
  cases hit : next f with
  | none => simp [step,hit]
  | some g =>
    obtain ⟨v,used⟩ := next_has_offer hit
    obtain ⟨thin,unique,support,_,fewer,exactly⟩ := offer_spec used
    exact ⟨by simpa only [step,hit,Option.getD_some] using exactly,by simpa only [step,hit,Option.getD_some] using support,
      Or.inr (by simpa only [step,hit,Option.getD_some] using And.intro thin (And.intro unique fewer))⟩

theorem iterate_speculation (k : Nat) (f : CNF Nat) :
    (step^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step^[k] f).vars ⊆ f.vars ∧
      (step^[k] f = f ∨ (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow (step^[k] f) = true ∧ (step^[k] f).Nodup)) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨whole,scope,form⟩ := ih (step f)
    obtain ⟨one,smaller,start⟩ := step_spec f
    refine ⟨whole.trans one,fun _ hx => smaller (scope hx),?_⟩
    rcases form with same | now
    · rw [same]
      exact start.imp_right fun ⟨n,d,_⟩ => ⟨n,d⟩
    · exact Or.inr now

theorem close_exact (f : CNF Nat) : close f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_speculation _ _).1

private theorem fixed_iterate {f : CNF Nat} (idle : next f = none) (k : Nat) : step^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,step,idle,Option.getD_none] using ih

private theorem rank_fuel (k : Nat) (f : CNF Nat) (enough : wideCount f ≤ k) :
    next (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : next f with
    | none => exact hit
    | some g =>
      obtain ⟨_,used⟩ := next_has_offer hit
      have reduced := (offer_spec used).2.2.2.2.1
      omega
  | succ k ih =>
    cases hit : next f with
    | none => rw [fixed_iterate hit,hit]
    | some g =>
      obtain ⟨_,used⟩ := next_has_offer hit
      have reduced := (offer_spec used).2.2.2.2.1
      rw [Function.iterate_succ_apply,step,hit,Option.getD_some]
      exact ih _ (by omega)

theorem close_fixed (f : CNF Nat) : next (close f) = none := rank_fuel _ _ (Nat.le_refl _)

def alphabet (f : CNF Nat) : List (Literal Nat) :=
  f.vars.flatMap fun x => [(x,false),(x,true)]

private theorem alphabet_length (f : CNF Nat) : (alphabet f).length = 2*f.vars.length := by
  simp [alphabet,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

/-- Used only in the cardinality proof. The closure does not enumerate these rows. -/
def boundedRows (letters : List (Literal Nat)) : Nat → CNF Nat
  | 0 => [[]]
  | k+1 => [] :: letters.flatMap fun l => (boundedRows letters k).map (l::·)

private theorem rows_membership {letters : List (Literal Nat)} {r : Clause Nat} {k : Nat}
    (inside : r ⊆ letters) (size : r.length ≤ k) : r ∈ boundedRows letters k := by
  induction k generalizing r with
  | zero =>
    have rEmpty : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    subst r
    exact List.mem_singleton_self _
  | succ k ih =>
    cases r with
    | nil => exact List.mem_cons_self
    | cons l tail =>
      have present := inside (List.mem_cons_self (a := l))
      have rest := ih (fun _ h => inside (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ size)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,present,List.mem_map_of_mem rest⟩)

private theorem flat_size (letters : List (Literal Nat)) (rows : CNF Nat) :
    (letters.flatMap fun l => rows.map (l::·)).length = letters.length*rows.length := by
  simp [List.length_flatMap,List.map_const',List.sum_replicate]

private theorem rows_count (letters : List (Literal Nat)) (k : Nat) :
    (boundedRows letters k).length ≤ (letters.length+1)^k := by
  induction k with
  | zero => simp [boundedRows]
  | succ k ih =>
    simp only [boundedRows,List.length_cons,flat_size]
    have nonzero : 1 ≤ (letters.length+1)^k := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ letters.length * (letters.length+1)^k + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) 1
      _ ≤ letters.length * (letters.length+1)^k + (letters.length+1)^k :=
        Nat.add_le_add_left nonzero _
      _ = _ := by rw [pow_succ]; ring

theorem distinct_row_bound {root state : CNF Nat}
    (sub : state.vars ⊆ root.vars) (thin : CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow state = true) (unique : state.Nodup) :
    state.length ≤ (2*root.vars.length+1)^3 := by
  have rows : state ⊆ boundedRows (alphabet root) 3 := by
    intro r hr
    apply rows_membership ?_ ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact _).mp thin r hr)
    intro l hl
    have present : l.1 ∈ root.vars := sub (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.mk.eta] using hl⟩)
    apply List.mem_flatMap.mpr
    refine ⟨l.1,present,?_⟩
    obtain ⟨v,b⟩ := l
    cases b <;> simp
  have finsets : state.toFinset ⊆ (boundedRows (alphabet root) 3).toFinset :=
    fun r hr => List.mem_toFinset.mpr (rows (List.mem_toFinset.mp hr))
  have cap := (Finset.card_le_card finsets).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup unique] at cap
  exact cap.trans (by simpa only [alphabet_length] using rows_count (alphabet root) 3)

#print axioms project_eval_exact
#print axioms offer_spec
#print axioms close_exact
#print axioms close_fixed
#print axioms distinct_row_bound

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent
