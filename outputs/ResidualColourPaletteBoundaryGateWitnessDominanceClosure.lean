import ResidualColourPaletteBoundaryGateWitnessDominanceNative

/-! Recompute dominance on the remaining alphabet. Rows never grow, and
after the first projection any changing round loses a distinct literal. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev State := CNF Nat × Bool
abbrev Refines (new prior : CNF Nat) := List.Forall₂ List.Sublist new prior
abbrev Short (rs : CNF Nat) := ∀ r ∈ rs,r.length ≤ 2
abbrev DistinctRows (rs : CNF Nat) := ∀ r ∈ rs,r.Nodup

def alphabetCount (rs : CNF Nat) : Nat := rs.flatten.dedup.length

def step (o : Oracle) (rs : CNF Nat) : CNF Nat := Dominance.project (o,rs)

def shortTest (rs : CNF Nat) : Bool := rs.all fun r => Decidable.decide (r.length ≤ 2)

def initial (stopAtBinary : Bool) (rs : CNF Nat) : State := (rs,stopAtBinary && shortTest rs)

def tick (mode : Oracle × Bool) (s : State) : State :=
  if s.2 then s else
    let next := step mode.1 s.1
    (next,(next == s.1) || (mode.2 && shortTest next))

def execute (mode : Bool) (q : Oracle × CNF Nat) : CNF Nat :=
  ((tick (q.1,mode))^[alphabetCount q.2+1] (initial mode q.2)).1

def stabilize (q : Oracle × CNF Nat) : CNF Nat := execute false q

def reduce (q : Oracle × CNF Nat) : CNF Nat := execute true q

theorem shortTest_exact {rs : CNF Nat} : shortTest rs = true ↔ Short rs := by
  simp only [shortTest,Short,List.all_eq_true,decide_eq_true_eq]

theorem refines_refl (rs : CNF Nat) : Refines rs rs := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons (List.Sublist.refl _) ih

theorem refines_trans {xs ys zs : CNF Nat} (first : Refines xs ys) (next : Refines ys zs) :
    Refines xs zs := by
  induction first generalizing zs with
  | nil => cases next; exact .nil
  | cons h tail ih =>
    cases next with
    | cons h' tail' => exact .cons (h.trans h') (ih tail')

theorem refines_flatten {xs ys : CNF Nat} (aligned : Refines xs ys) :
    xs.flatten.Sublist ys.flatten := by
  induction aligned with
  | nil => exact List.Sublist.refl _
  | cons h tl ih => exact h.append ih

theorem refines_preserves_width {xs ys : CNF Nat} (aligned : Refines xs ys) {k : Nat}
    (bound : ∀ r ∈ ys,r.length ≤ k) : ∀ r ∈ xs,r.length ≤ k := by
  induction aligned with
  | nil => simp
  | cons h tl ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · exact h.length_le.trans (bound _ List.mem_cons_self)
    · exact ih (fun x hx => bound x (List.mem_cons_of_mem _ hx)) r tail

theorem step_refines (o : Oracle) (rs : CNF Nat) : Refines (step o rs) rs := by
  let keep := kept (Exchange.Quotient.census (o,rs))
  change Refines (rs.map fun r => narrowRow (keep,r)) rs
  generalize keep = xs
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons (narrowRow_sublist _) ih

theorem step_distinct (o : Oracle) (rs : CNF Nat) : DistinctRows (step o rs) := by
  intro r hr
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hr
  exact List.nodup_dedup _

theorem step_alphabet {o : Oracle} {rs : CNF Nat} {l : Literal Nat} :
    l ∈ (step o rs).flatten ↔ l ∈ kept (Exchange.Quotient.census (o,rs)) := by
  constructor
  · intro found
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp found
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp hr
    exact (narrowRow_exact.mp used).2
  · intro found
    have alpha := kept_subset _ found
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (List.mem_dedup.mp alpha)
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hr,narrowRow_exact.mpr ⟨used,found⟩⟩

private theorem count_finset (rs : CNF Nat) : alphabetCount rs = rs.flatten.toFinset.card := by
  unfold alphabetCount
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext l
  simp

theorem count_mono {xs ys : CNF Nat} (aligned : Refines xs ys) :
    alphabetCount xs ≤ alphabetCount ys := by
  rw [count_finset,count_finset]
  exact Finset.card_le_card (fun _ h => List.mem_toFinset.mpr ((refines_flatten aligned).subset (List.mem_toFinset.mp h)))

theorem step_strict {o : Oracle} {rs : CNF Nat} (unique : DistinctRows rs) (moved : step o rs ≠ rs) :
    alphabetCount (step o rs) < alphabetCount rs := by
  rw [count_finset,count_finset]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  have sub : (step o rs).flatten.toFinset ⊆ rs.flatten.toFinset := fun _ h =>
    List.mem_toFinset.mpr ((refines_flatten (step_refines o rs)).subset (List.mem_toFinset.mp h))
  refine ⟨sub,?_⟩
  intro same
  apply moved
  change (rs.map (fun r => narrowRow (kept (Exchange.Quotient.census (o,rs)),r))) = rs
  suffices rs.map (fun r => narrowRow (kept (Exchange.Quotient.census (o,rs)),r)) = rs.map id by
    simpa only [List.map_id] using this
  apply List.map_inj_left.mpr
  intro r hr
  have keep (l : Literal Nat) (hl : l ∈ r) :
      (kept (Exchange.Quotient.census (o,rs))).contains l = true := by
    apply List.contains_iff_mem.mpr
    apply step_alphabet.mp
    apply List.mem_toFinset.mp
    rw [same]
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨r,hr,hl⟩)
  have projected : r.filter (kept (Exchange.Quotient.census (o,rs))).contains = r :=
    List.filter_eq_self.mpr keep
  exact (congrArg List.dedup projected).trans (List.dedup_eq_self.mpr (unique _ hr))

theorem rounds_refine (o : Oracle) (rs : CNF Nat) (n : Nat) :
    Refines ((step o)^[n] rs) rs := by
  induction n with
  | zero => exact refines_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact refines_trans (step_refines _ _) ih

theorem rounds_fixed (o : Oracle) (rs : CNF Nat) (unique : DistinctRows rs) (n : Nat)
    (enough : alphabetCount rs ≤ n) : step o ((step o)^[n] rs) = (step o)^[n] rs := by
  induction n generalizing rs with
  | zero =>
    by_contra moved
    have drop := step_strict unique moved
    omega
  | succ n ih =>
    by_cases same : step o rs = rs
    · simpa only [Function.iterate_fixed same] using same
    · rw [Function.iterate_succ_apply]
      have drop := step_strict unique same
      exact ih _ (step_distinct _ _) (by omega)

theorem fixed_at_fuel (o : Oracle) (rs : CNF Nat) :
    step o ((step o)^[alphabetCount rs+1] rs) = (step o)^[alphabetCount rs+1] rs := by
  rw [Function.iterate_succ_apply]
  exact rounds_fixed o _ (step_distinct o rs) _ (count_mono (step_refines o rs))

theorem tick_refines (mode : Oracle × Bool) (s : State) : Refines (tick mode s).1 s.1 := by
  unfold tick
  split
  · exact refines_refl _
  · exact step_refines _ _

theorem tick_rounds_refine (mode : Oracle × Bool) (rs : CNF Nat) (n : Nat) :
    Refines ((tick mode)^[n] (initial mode.2 rs)).1 rs := by
  induction n with
  | zero => exact refines_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact refines_trans (tick_refines _ _) ih

private def Terminal (mode : Oracle × Bool) (rs : CNF Nat) : Prop :=
  step mode.1 rs = rs ∨ mode.2 = true ∧ Short rs

private theorem tick_terminal {mode : Oracle × Bool} {s : State}
    (known : s.2 = true → Terminal mode s.1) : (tick mode s).2 = true → Terminal mode (tick mode s).1 := by
  unfold tick
  split
  · exact known
  · intro marked
    rcases Bool.or_eq_true_iff.mp marked with same | binary
    · exact .inl (congrArg (step mode.1) (beq_iff_eq.mp same))
    · exact .inr ⟨(Bool.and_eq_true_iff.mp binary).1,shortTest_exact.mp (Bool.and_eq_true_iff.mp binary).2⟩

private theorem tick_compare {mode : Oracle × Bool} {s : State} {rs : CNF Nat}
    (known : s.2 = true → Terminal mode s.1)
    (compare : (mode.2 = true ∧ Short s.1) ∨ s.1 = rs) :
    (mode.2 = true ∧ Short (tick mode s).1) ∨ (tick mode s).1 = step mode.1 rs := by
  cases flag : s.2 with
  | true =>
    have remains : (tick mode s).1 = s.1 := by simp [tick,flag]
    rw [remains]
    rcases compare with binary | equal
    · exact .inl binary
    · rcases known flag with fixed | binary
      · exact .inr (fixed.symm.trans (congrArg (step mode.1) equal))
      · exact .inl binary
  | false =>
    have advances : (tick mode s).1 = step mode.1 s.1 := by simp [tick,flag]
    rw [advances]
    rcases compare with ⟨on,small⟩ | equal
    · exact .inl ⟨on,project_width small⟩
    · exact .inr (congrArg (step mode.1) equal)

theorem tick_rounds_compare (mode : Oracle × Bool) (rs : CNF Nat) (n : Nat) :
    let st := (tick mode)^[n] (initial mode.2 rs)
    (st.2 = true → Terminal mode st.1) ∧
      ((mode.2 = true ∧ Short st.1) ∨ st.1 = (step mode.1)^[n] rs) := by
  induction n with
  | zero =>
    refine ⟨?_,.inr rfl⟩
    intro marked
    exact .inr ⟨(Bool.and_eq_true_iff.mp marked).1,shortTest_exact.mp (Bool.and_eq_true_iff.mp marked).2⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨tick_terminal ih.1,tick_compare ih.1 ih.2⟩

theorem stabilize_rounds (q : Oracle × CNF Nat) :
    stabilize q = (step q.1)^[alphabetCount q.2+1] q.2 := by
  rcases (tick_rounds_compare (q.1,false) q.2 _).2 with impossible | same
  · exact (Bool.false_ne_true impossible.1).elim
  · exact same

theorem stabilize_fixed (q : Oracle × CNF Nat) : step q.1 (stabilize q) = stabilize q := by
  rw [stabilize_rounds]
  exact fixed_at_fuel _ _

theorem reduce_or_stabilize (q : Oracle × CNF Nat) : Short (reduce q) ∨ reduce q = stabilize q := by
  rw [stabilize_rounds]
  rcases (tick_rounds_compare (q.1,true) q.2 _).2 with binary | same
  · exact .inl binary.2
  · exact .inr same

theorem reduce_short_of_stable (q : Oracle × CNF Nat) (short : Short (stabilize q)) :
    Short (reduce q) := by
  rcases reduce_or_stabilize q with done | same
  · exact done
  · rw [same]
    exact short

theorem reduce_short_of_step (q : Oracle × CNF Nat) (small : Short (step q.1 q.2)) : Short (reduce q) := by
  apply reduce_short_of_stable q
  rw [stabilize_rounds,Function.iterate_succ_apply]
  exact refines_preserves_width (rounds_refine _ _ _) small

theorem reduce_short_after (q : Oracle × CNF Nat) (i : Nat) (within : i ≤ alphabetCount q.2+1)
    (short : Short ((step q.1)^[i] q.2)) : Short (reduce q) := by
  apply reduce_short_of_stable q
  have split : alphabetCount q.2+1 = (alphabetCount q.2+1-i)+i := by omega
  rw [stabilize_rounds,split,Function.iterate_add_apply]
  exact refines_preserves_width (rounds_refine _ _ _) short

theorem execute_refines (mode : Bool) (q : Oracle × CNF Nat) : Refines (execute mode q) q.2 :=
  tick_rounds_refine _ _ _

theorem execute_exact {b rs : CNF Nat} (thin : Binary b) (mode : Bool) :
    (b ++ execute mode (build b,rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  have all (i : Nat) :
      (b ++ ((tick (build b,mode))^[i] (initial mode rs)).1).Satisfiable ↔ (b ++ rs).Satisfiable := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      unfold tick
      split
      · exact ih
      · exact (project_exact thin).trans ih
  exact all _

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure