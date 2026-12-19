import ResidualColourPaletteBoundaryGateWitnessTwoWayReplacement

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000

def stage (o : Oracle) (q : Book × CNF Nat) : CNF Nat :=
  let prior := Blockers.project q.1 q.2
  if prior == q.2 then
    match choose (o,q.1) with
    | some p => cut q.2 p.1.1.2
    | none => prior
  else prior

def tick (o : Oracle) (s : Iteration) : Iteration :=
  if s.1.2 then s else
    let next := stage o (s.2,s.1.1)
    ((next,(next == s.1.1) || Closure.shortTest next),restrict (alphabet next) s.2)

def execute (q : Oracle × CNF Nat) : CNF Nat :=
  if Closure.shortTest q.2 then q.2 else
    ((tick q.1)^[Closure.alphabetCount q.2+2] (start true q)).1.1

theorem stage_uniform (o : Oracle) (cs : Book) (rs : CNF Nat) :
    ∃ keep : Clause Nat, stage o (cs,rs) = rs.map fun r => narrowRow (keep,r) := by
  unfold stage
  dsimp only
  split
  · split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem stage_refines (o : Oracle) (cs : Book) (rs : CNF Nat) :
    Closure.Refines (stage o (cs,rs)) rs := by
  obtain ⟨keep,form⟩ := stage_uniform o cs rs
  rw [form]
  clear form
  induction rs with
  | nil => exact .nil
  | cons r tail ih => exact .cons (narrowRow_sublist _) ih

theorem stage_rows_distinct (o : Oracle) (cs : Book) (rs : CNF Nat) :
    Closure.DistinctRows (stage o (cs,rs)) := by
  obtain ⟨keep,form⟩ := stage_uniform o cs rs
  rw [form]
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact List.nodup_dedup _

private theorem count_eq (rs : CNF Nat) : Closure.alphabetCount rs = rs.flatten.toFinset.card := by
  unfold Closure.alphabetCount
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext l
  simp

theorem stage_strict {o : Oracle} {cs : Book} {rs : CNF Nat} (distinct : Closure.DistinctRows rs)
    (changed : stage o (cs,rs) ≠ rs) :
    Closure.alphabetCount (stage o (cs,rs)) < Closure.alphabetCount rs := by
  rw [count_eq,count_eq]
  apply Finset.card_lt_card
  have sub : (stage o (cs,rs)).flatten.toFinset ⊆ rs.flatten.toFinset := fun _ h =>
    List.mem_toFinset.mpr ((Closure.refines_flatten (stage_refines o cs rs)).subset (List.mem_toFinset.mp h))
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same => changed ?_⟩
  obtain ⟨keep,shape⟩ := stage_uniform o cs rs
  rw [shape]
  suffices rs.map (fun r => narrowRow (keep,r)) = rs.map id by simpa only [List.map_id] using this
  apply List.map_inj_left.mpr
  intro r hr
  have all (l : Lit) (hl : l ∈ r) : keep.contains l = true := by
    have original := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨r,hr,hl⟩)
    rw [← same,shape] at original
    obtain ⟨narrow,haveRow,used⟩ := List.mem_flatten.mp (List.mem_toFinset.mp original)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp haveRow
    exact List.contains_iff_mem.mpr (narrowRow_exact.mp used).2
  unfold narrowRow
  rw [List.filter_eq_self.mpr all,List.dedup_eq_self.mpr (distinct _ hr)]
  rfl

theorem stage_correct {o : Oracle} {rs : CNF Nat} {cs : Book} (valid : Correct o rs cs) :
    Correct o (stage o (cs,rs)) (restrict (alphabet (stage o (cs,rs))) cs) := by
  obtain ⟨keep,form⟩ := stage_uniform o cs rs
  rw [form]
  exact restrict_correct valid keep

theorem stage_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book}
    (valid : Correct (build b) rs cs) :
    (b ++ stage (build b) (cs,rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  have ordinary : (b ++ Blockers.project cs rs).Satisfiable ↔ (b ++ rs).Satisfiable := by
    rw [project_eq valid]
    exact Dominance.project_exact thin
  unfold stage
  dsimp only
  split
  · split
    · rename_i p chosen
      exact chosen_cut_exact thin valid chosen
    · exact ordinary
  · exact ordinary

theorem tick_refines (o : Oracle) (s : Iteration) : Closure.Refines (tick o s).1.1 s.1.1 := by
  unfold tick
  split
  · exact Closure.refines_refl _
  · exact stage_refines _ _ _

theorem tick_correct {o : Oracle} {s : Iteration} (valid : Correct o s.1.1 s.2) :
    Correct o (tick o s).1.1 (tick o s).2 := by
  unfold tick
  split
  · exact valid
  · exact stage_correct valid

theorem tick_exact {b : CNF Nat} (thin : Binary b) {s : Iteration}
    (valid : Correct (build b) s.1.1 s.2) :
    (b ++ (tick (build b) s).1.1).Satisfiable ↔ (b ++ s.1.1).Satisfiable := by
  unfold tick
  split
  · rfl
  · exact stage_exact thin valid

theorem iterations_refine (q : Oracle × CNF Nat) (i : Nat) :
    Closure.Refines ((tick q.1)^[i] (start true q)).1.1 q.2 := by
  induction i with
  | zero => exact Closure.refines_refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Closure.refines_trans (tick_refines _ _) ih

theorem iterations_correct (q : Oracle × CNF Nat) (i : Nat) :
    let s := (tick q.1)^[i] (start true q)
    Correct q.1 s.1.1 s.2 := by
  induction i with
  | zero => exact prepare_correct _ _
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact tick_correct ih

attribute [local irreducible] tick Blockers.tick

theorem execute_exact {b rs : CNF Nat} (thin : Binary b) :
    (b ++ execute (build b,rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  have iter (i : Nat) :
      (b ++ ((tick (build b))^[i] (start true (build b,rs))).1.1).Satisfiable ↔ (b ++ rs).Satisfiable := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let s := (tick (build b))^[i] (start true (build b,rs))
      have valid : Correct (build b) s.1.1 s.2 := iterations_correct (build b,rs) i
      exact (tick_exact (s := s) thin valid).trans ih
  simp only [execute]
  split
  · rfl
  · exact iter _

private theorem tick_fixed {o : Oracle} {s : Iteration} (done : s.1.2 = true) : tick o s = s := by
  simp [tick,done]

private theorem after_if_distinct {o : Oracle} {s : Iteration}
    (unique : Closure.DistinctRows s.1.1) (n : Nat) (remaining : Closure.alphabetCount s.1.1 < n) :
    ((tick o)^[n] s).1.2 = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases done : s.1.2 = true
    · rw [Function.iterate_fixed (tick_fixed done)]
      exact done
    · have go : s.1.2 = false := Bool.eq_false_iff.mpr done
      rw [Function.iterate_succ_apply]
      by_cases same : stage o (s.2,s.1.1) = s.1.1
      · have tagged : (tick o s).1.2 = true := by simp [tick,go,same]
        rw [Function.iterate_fixed (tick_fixed tagged)]
        exact tagged
      · have less := stage_strict unique same
        have shortCount : Closure.alphabetCount (tick o s).1.1 < n := by
          simp only [tick,go,Bool.false_eq_true,ite_false]
          omega
        have noDup : Closure.DistinctRows (tick o s).1.1 := by
          simpa [tick,go] using stage_rows_distinct o s.2 s.1.1
        exact ih noDup shortCount

theorem halts_at_fuel (q : Oracle × CNF Nat) :
    ((tick q.1)^[Closure.alphabetCount q.2+2] (start true q)).1.2 = true := by
  by_cases ready : Closure.shortTest q.2 = true
  · have initialized : (start true q).1.2 = true := by simpa [start,Closure.initial] using ready
    rw [Function.iterate_fixed (tick_fixed initialized)]
    exact initialized
  · have cold : (start true q).1.2 = false := by
      simp [start,Closure.initial,Bool.eq_false_iff.mpr ready]
    rw [Function.iterate_succ_apply]
    have unique : Closure.DistinctRows (tick q.1 (start true q)).1.1 := by
      simp only [tick,cold,Bool.false_eq_true,ite_false]
      exact stage_rows_distinct q.1 (prepare q) q.2
    have bound := Closure.count_mono (tick_refines q.1 (start true q))
    exact after_if_distinct unique _ (Nat.lt_succ_of_le bound)

private theorem old_tick_fixed {s : Iteration} (h : s.1.2 = true) : Blockers.tick true s = s := by
  simp only [Blockers.tick,h,ite_true]

private theorem old_short_mark (q : Oracle × CNF Nat) (i : Nat) :
    Closure.Short ((Blockers.tick true)^[i] (start true q)).1.1 →
      ((Blockers.tick true)^[i] (start true q)).1.2 = true := by
  cases i with
  | zero => intro known; exact Closure.shortTest_exact.mpr known
  | succ i =>
    rw [Function.iterate_succ_apply']
    let s : Iteration := (Blockers.tick true)^[i] (start true q)
    change Closure.Short (Blockers.tick true s).1.1 → (Blockers.tick true s).1.2 = true
    by_cases h : s.1.2 = true
    · rw [old_tick_fixed h]
      exact fun _ => h
    · have off := Bool.eq_false_iff.mpr h
      simp only [Blockers.tick,off,Bool.false_eq_true,ite_false,Bool.true_and]
      intro small
      exact Bool.or_eq_true_iff.mpr (.inr (Closure.shortTest_exact.mpr small))

theorem iter_comparison (q : Oracle × CNF Nat) (i : Nat) :
    let old := (Blockers.tick true)^[i] (start true q)
    let new := (tick q.1)^[i] (start true q)
    new = old ∨ (old.1.2 = true ∧ ¬ Closure.Short old.1.1) := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with same | ⟨halt,wide⟩
    · rw [same]
      let s := (Blockers.tick true)^[i] (start true q)
      change tick q.1 s = Blockers.tick true s ∨ ((Blockers.tick true s).1.2 = true ∧
        ¬ Closure.Short (Blockers.tick true s).1.1)
      by_cases done : s.1.2 = true
      · exact .inl (by simp [tick,Blockers.tick,done])
      · have live : s.1.2 = false := Bool.eq_false_iff.mpr done
        have notShort : ¬ Closure.Short s.1.1 := fun short => done (old_short_mark q i short)
        by_cases eq : (Blockers.project s.2 s.1.1 == s.1.1) = true
        · have same := beq_iff_eq.mp eq
          exact .inr ⟨by simp [Blockers.tick,live,eq],by simpa [Blockers.tick,live,same] using notShort⟩
        · have moved := Bool.eq_false_iff.mpr eq
          exact .inl (by simp [tick,Blockers.tick,live,stage,moved])
    · rw [old_tick_fixed halt]
      exact .inr ⟨halt,wide⟩

theorem preserves_binary (q : Oracle × CNF Nat) (wasShort : Closure.Short (Blockers.execute true q)) :
    Closure.Short (execute q) := by
  by_cases ready : Closure.shortTest q.2 = true
  · simpa [execute,ready] using Closure.shortTest_exact.mp ready
  · have previous :
        Closure.Short ((Blockers.tick true)^[Closure.alphabetCount q.2+1] (start true q)).1.1 := by
      simpa [Blockers.execute,Closure.initial,ready] using wasShort
    have halt := old_short_mark q _ previous
    have longer :
        Closure.Short ((Blockers.tick true)^[Closure.alphabetCount q.2+2] (start true q)).1.1 := by
      rw [show Closure.alphabetCount q.2+2 = (Closure.alphabetCount q.2+1)+1 by omega,
        Function.iterate_succ_apply']
      rw [old_tick_fixed halt]
      exact previous
    rcases iter_comparison q (Closure.alphabetCount q.2+2) with agrees | ⟨_,wide⟩
    · simpa [execute,ready,agrees] using longer
    · exact (wide longer).elim

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay
