import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationRules

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000

def stage (g : Background) (q : Book × CNF Nat) : CNF Nat :=
  let prior := Synchronized.stage g q
  if prior == q.2 then
    let bank := reports (g.2,q.2)
    if (dead bank).isEmpty then
      match choose (g.2,bank,q.1) with
      | some p => TwoWay.cut q.2 p.1.1.2
      | none => prior
    else prune (bank,q.2)
  else prior

def tick (g : Background) (s : Iteration) : Iteration :=
  if s.1.2 then s else
    let next := stage g (s.2,s.1.1)
    ((next,(next == s.1.1) || Closure.shortTest next),restrict (alphabet next) s.2)

def execute (q : Background × CNF Nat) : CNF Nat :=
  if Closure.shortTest q.2 then q.2 else
    ((tick q.1)^[Closure.alphabetCount q.2+2] (Refutation.initial q)).1.1

theorem stage_uniform (g : Background) (cs : Book) (rs : CNF Nat) :
    ∃ keep : Clause Nat, stage g (cs,rs) = rs.map fun r => narrowRow (keep,r) := by
  unfold stage
  dsimp only
  split
  · split
    · split
      · exact ⟨_,rfl⟩
      · exact Synchronized.stage_uniform g cs rs
    · exact ⟨_,rfl⟩
  · exact Synchronized.stage_uniform g cs rs

private theorem map_refines (keep : Clause Nat) (rs : CNF Nat) :
    Closure.Refines (rs.map fun r => narrowRow (keep,r)) rs := by
  induction rs with
  | nil => exact .nil
  | cons r tail ih => exact .cons (narrowRow_sublist _) ih

theorem stage_refines (g : Background) (cs : Book) (rs : CNF Nat) :
    Closure.Refines (stage g (cs,rs)) rs := by
  obtain ⟨keep,form⟩ := stage_uniform g cs rs
  rw [form]
  exact map_refines keep rs

theorem stage_rows_distinct (g : Background) (cs : Book) (rs : CNF Nat) :
    Closure.DistinctRows (stage g (cs,rs)) := by
  obtain ⟨keep,form⟩ := stage_uniform g cs rs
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

theorem stage_strict {g : Background} {cs : Book} {rs : CNF Nat} (distinct : Closure.DistinctRows rs)
    (changed : stage g (cs,rs) ≠ rs) :
    Closure.alphabetCount (stage g (cs,rs)) < Closure.alphabetCount rs := by
  rw [count_eq,count_eq]
  apply Finset.card_lt_card
  have sub : (stage g (cs,rs)).flatten.toFinset ⊆ rs.flatten.toFinset := fun _ h =>
    List.mem_toFinset.mpr ((Closure.refines_flatten (stage_refines g cs rs)).subset (List.mem_toFinset.mp h))
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same => changed ?_⟩
  obtain ⟨keep,shape⟩ := stage_uniform g cs rs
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

theorem stage_correct {g : Background} {rs : CNF Nat} {cs : Book} (valid : Correct g.2 rs cs) :
    Correct g.2 (stage g (cs,rs)) (restrict (alphabet (stage g (cs,rs))) cs) := by
  obtain ⟨keep,form⟩ := stage_uniform g cs rs
  rw [form]
  exact restrict_correct valid keep

theorem stage_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book}
    (valid : Correct (build b) rs cs) :
    (b ++ stage (b,build b) (cs,rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  have ordinary := Synchronized.stage_exact thin valid
  unfold stage
  dsimp only
  split
  · split
    · split
      · rename_i p selected
        exact chosen_cut_exact thin valid selected
      · exact ordinary
    · exact prune_exact thin
  · exact ordinary

theorem tick_refines (g : Background) (s : Iteration) : Closure.Refines (tick g s).1.1 s.1.1 := by
  unfold tick
  split
  · exact Closure.refines_refl _
  · exact stage_refines _ _ _

theorem tick_correct {g : Background} {s : Iteration} (valid : Correct g.2 s.1.1 s.2) :
    Correct g.2 (tick g s).1.1 (tick g s).2 := by
  unfold tick
  split
  · exact valid
  · exact stage_correct valid

theorem tick_exact {b : CNF Nat} (thin : Binary b) {s : Iteration}
    (valid : Correct (build b) s.1.1 s.2) :
    (b ++ (tick (b,build b) s).1.1).Satisfiable ↔ (b ++ s.1.1).Satisfiable := by
  unfold tick
  split
  · rfl
  · exact stage_exact thin valid

theorem iterations_refine (q : Background × CNF Nat) (i : Nat) :
    Closure.Refines ((tick q.1)^[i] (Refutation.initial q)).1.1 q.2 := by
  induction i with
  | zero => exact Closure.refines_refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Closure.refines_trans (tick_refines _ _) ih

theorem iterations_correct (q : Background × CNF Nat) (i : Nat) :
    let s := (tick q.1)^[i] (Refutation.initial q)
    Correct q.1.2 s.1.1 s.2 := by
  induction i with
  | zero => exact prepare_correct _ _
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact tick_correct ih

attribute [local irreducible] tick Synchronized.tick

theorem execute_exact {b rs : CNF Nat} (thin : Binary b) :
    (b ++ execute ((b,build b),rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  let q := ((b,build b),rs)
  have iter (i : Nat) :
      (b ++ ((tick q.1)^[i] (Refutation.initial q)).1.1).Satisfiable ↔ (b ++ rs).Satisfiable := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let s := (tick q.1)^[i] (Refutation.initial q)
      have valid : Correct (build b) s.1.1 s.2 := iterations_correct q i
      exact (tick_exact (s := s) thin valid).trans ih
  simp only [execute]
  split
  · rfl
  · exact iter _

private theorem tick_fixed {g : Background} {s : Iteration} (done : s.1.2 = true) : tick g s = s := by
  simp [tick,done]

private theorem after_if_distinct {g : Background} {s : Iteration}
    (unique : Closure.DistinctRows s.1.1) (n : Nat) (remaining : Closure.alphabetCount s.1.1 < n) :
    ((tick g)^[n] s).1.2 = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases done : s.1.2 = true
    · rw [Function.iterate_fixed (tick_fixed done)]
      exact done
    · have go : s.1.2 = false := Bool.eq_false_iff.mpr done
      rw [Function.iterate_succ_apply]
      by_cases same : stage g (s.2,s.1.1) = s.1.1
      · have tagged : (tick g s).1.2 = true := by simp [tick,go,same]
        rw [Function.iterate_fixed (tick_fixed tagged)]
        exact tagged
      · have less := stage_strict unique same
        have shortCount : Closure.alphabetCount (tick g s).1.1 < n := by
          simp only [tick,go,Bool.false_eq_true,ite_false]
          omega
        have noDup : Closure.DistinctRows (tick g s).1.1 := by
          simpa [tick,go] using stage_rows_distinct g s.2 s.1.1
        exact ih noDup shortCount

theorem halts_at_fuel (q : Background × CNF Nat) :
    ((tick q.1)^[Closure.alphabetCount q.2+2] (Refutation.initial q)).1.2 = true := by
  by_cases ready : Closure.shortTest q.2 = true
  · have initialized : (Refutation.initial q).1.2 = true := by
      simpa [Refutation.initial,start,Closure.initial] using ready
    rw [Function.iterate_fixed (tick_fixed initialized)]
    exact initialized
  · have cold : (Refutation.initial q).1.2 = false := by
      simp [Refutation.initial,start,Closure.initial,Bool.eq_false_iff.mpr ready]
    rw [Function.iterate_succ_apply]
    have unique : Closure.DistinctRows (tick q.1 (Refutation.initial q)).1.1 := by
      simp only [tick,cold,Bool.false_eq_true,ite_false]
      exact stage_rows_distinct q.1 (prepare (q.1.2,q.2)) q.2
    have bound := Closure.count_mono (tick_refines q.1 (Refutation.initial q))
    exact after_if_distinct unique _ (Nat.lt_succ_of_le bound)

private theorem old_tick_fixed {g : Background} {s : Iteration} (h : s.1.2 = true) :
    Synchronized.tick g s = s := by
  simp only [Synchronized.tick,h,ite_true]

private theorem old_short_mark (q : Background × CNF Nat) (i : Nat) :
    Closure.Short ((Synchronized.tick q.1)^[i] (Refutation.initial q)).1.1 →
      ((Synchronized.tick q.1)^[i] (Refutation.initial q)).1.2 = true := by
  cases i with
  | zero => intro known; exact Closure.shortTest_exact.mpr known
  | succ i =>
    rw [Function.iterate_succ_apply']
    let s : Iteration := (Synchronized.tick q.1)^[i] (Refutation.initial q)
    change Closure.Short (Synchronized.tick q.1 s).1.1 → (Synchronized.tick q.1 s).1.2 = true
    by_cases h : s.1.2 = true
    · rw [old_tick_fixed (g := q.1) h]
      exact fun _ => h
    · have off := Bool.eq_false_iff.mpr h
      simp only [Synchronized.tick,off,Bool.false_eq_true,ite_false]
      intro small
      exact Bool.or_eq_true_iff.mpr (.inr (Closure.shortTest_exact.mpr small))

theorem iter_comparison (q : Background × CNF Nat) (i : Nat) :
    let old := (Synchronized.tick q.1)^[i] (Refutation.initial q)
    let new := (tick q.1)^[i] (Refutation.initial q)
    new = old ∨ (old.1.2 = true ∧ ¬ Closure.Short old.1.1) := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with same | ⟨halt,wide⟩
    · rw [same]
      let s := (Synchronized.tick q.1)^[i] (Refutation.initial q)
      change tick q.1 s = Synchronized.tick q.1 s ∨
        ((Synchronized.tick q.1 s).1.2 = true ∧ ¬ Closure.Short (Synchronized.tick q.1 s).1.1)
      by_cases done : s.1.2 = true
      · exact .inl (by simp [tick,Synchronized.tick,done])
      · have live : s.1.2 = false := Bool.eq_false_iff.mpr done
        have notShort : ¬ Closure.Short s.1.1 := fun short => done (old_short_mark q i short)
        by_cases eq : (Synchronized.stage q.1 (s.2,s.1.1) == s.1.1) = true
        · have same := beq_iff_eq.mp eq
          exact .inr ⟨by simp [Synchronized.tick,live,eq],
            by simpa [Synchronized.tick,live,same] using notShort⟩
        · have moved := Bool.eq_false_iff.mpr eq
          exact .inl (by simp [tick,Synchronized.tick,live,stage,moved])
    · rw [old_tick_fixed (g := q.1) halt]
      exact .inr ⟨halt,wide⟩

theorem preserves_binary (q : Background × CNF Nat)
    (wasShort : Closure.Short (Synchronized.execute q)) : Closure.Short (execute q) := by
  by_cases ready : Closure.shortTest q.2 = true
  · simpa [execute,ready] using Closure.shortTest_exact.mp ready
  · have previous :
        Closure.Short ((Synchronized.tick q.1)^[Closure.alphabetCount q.2+2] (Refutation.initial q)).1.1 := by
      simpa [Synchronized.execute,ready] using wasShort
    rcases iter_comparison q (Closure.alphabetCount q.2+2) with agrees | ⟨_,wide⟩
    · simpa [execute,ready,agrees] using previous
    · exact (wide previous).elim

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned
