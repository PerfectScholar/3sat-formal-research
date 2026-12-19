import ResidualContextGroundSeparatorPairQuotientNative

/-! Repeat signed contraction while an exact edge remains. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure

open Cslib.Logic.PL Cslib.Complexity PhaseJoin Function Finset
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1400000
attribute [local irreducible] Quotient.evidence Quotient.run Quotient.attempt Quotient.solveCNF Raw.decode

def step (rank cap held width : Nat) (s : Mixed) : Option Mixed :=
  let delta := evidence rank cap held width s
  if delta.2.isEmpty then none else some (applyTable (table s delta.2) (s.1,s.2 ++ delta.1))

theorem step_none {rank cap held width : Nat} {s : Mixed} :
    step rank cap held width s = none ↔ (evidence rank cap held width s).2 = [] := by
  unfold step
  cases evidence rank cap held width s with
  | mk rows edges => cases edges <;> simp

theorem step_output {rank cap held width : Nat} {s t : Mixed}
    (h : step rank cap held width s = some t) :
    t = Quotient.run rank cap held width s ∧ (evidence rank cap held width s).2 ≠ [] := by
  have nonempty : (evidence rank cap held width s).2 ≠ [] := fun h' => by
    cases h.symm.trans (step_none.mpr h')
  have nonemptyTest : (evidence rank cap held width s).2.isEmpty = false :=
    Bool.eq_false_iff.mpr fun h' => nonempty (List.isEmpty_iff.mp h')
  have eq : some (Quotient.run rank cap held width s) = some t := by
    simpa only [step,nonemptyTest,Bool.false_eq_true,ite_false,Quotient.run,prepare] using h
  exact ⟨(Option.some.inj eq).symm,nonempty⟩

theorem step_strict {rank cap held width : Nat} {s t : Mixed}
    (h : step rank cap held width s = some t) : (Split.candidates t).length < (Split.candidates s).length := by
  obtain ⟨rfl,nonempty⟩ := step_output h
  obtain ⟨e,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact Quotient.run_strict used

def advance (rank cap held width : Nat) (s : Mixed) : Mixed := (step rank cap held width s).getD s

def fuel (s : Mixed) : Nat := (Split.candidates s).length

def close (rank cap held width : Nat) (s : Mixed) : Mixed := (advance rank cap held width)^[fuel s] s

theorem advance_sat (rank cap held width : Nat) (s : Mixed) :
    Satisfiable (advance rank cap held width s) ↔ Satisfiable s := by
  cases h : step rank cap held width s with
  | none => simp only [advance,h,Option.getD_none]
  | some t => simpa only [advance,h,Option.getD_some,(step_output h).1] using Quotient.run_sat rank cap held width s

theorem iterate_sat (rank cap held width k : Nat) (s : Mixed) :
    Satisfiable ((advance rank cap held width)^[k] s) ↔ Satisfiable s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_sat ..).trans ih

theorem close_sat (rank cap held width : Nat) (s : Mixed) :
    Satisfiable (close rank cap held width s) ↔ Satisfiable s := iterate_sat ..

private theorem frozen {rank cap held width : Nat} {s : Mixed}
    (done : step rank cap held width s = none) (k : Nat) : (advance rank cap held width)^[k] s = s :=
  Function.iterate_fixed (by rw [advance,done]; rfl) k

theorem saturation_of_fuel (rank cap held width k : Nat) (s : Mixed) (enough : fuel s ≤ k) :
    step rank cap held width ((advance rank cap held width)^[k] s) = none := by
  induction k generalizing s with
  | zero =>
    change step rank cap held width s = none
    cases h : step rank cap held width s with
    | none => rfl
    | some t =>
      have less := step_strict h
      unfold fuel at enough
      omega
  | succ k ih =>
    cases h : step rank cap held width s with
    | none => rw [frozen h,h]
    | some t =>
      have smaller := step_strict h
      rw [Function.iterate_succ_apply,advance,h,Option.getD_some]
      exact ih t (by unfold fuel at *; omega)

theorem close_fixed (rank cap held width : Nat) (s : Mixed) :
    (evidence rank cap held width (close rank cap held width s)).2 = [] :=
  step_none.mp (saturation_of_fuel rank cap held width (fuel s) s le_rfl)

theorem close_idempotent (rank cap held width : Nat) (s : Mixed) :
    close rank cap held width (close rank cap held width s) = close rank cap held width s :=
  frozen (step_none.mpr (close_fixed rank cap held width s)) _

theorem iterate_count (rank cap held width k : Nat) (s : Mixed) :
    fuel ((advance rank cap held width)^[k] s) ≤ fuel s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let t := (advance rank cap held width)^[k] s
    cases h : step rank cap held width t with
    | none =>
      change fuel (advance rank cap held width t) ≤ fuel s
      rw [advance,h,Option.getD_none]
      exact ih
    | some out =>
      change fuel (advance rank cap held width t) ≤ fuel s
      rw [advance,h,Option.getD_some]
      exact (Nat.le_of_lt (step_strict h)).trans ih

theorem close_lt_of_first {rank cap held width : Nat} {s t : Mixed}
    (hit : step rank cap held width s = some t) : fuel (close rank cap held width s) < fuel s := by
  have less : fuel t < fuel s := step_strict hit
  unfold close
  cases count : fuel s with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply,advance,hit,Option.getD_some]
    rw [count] at less
    exact (iterate_count rank cap held width k t).trans_lt less

theorem fixed_of_no_denials {rank cap held width : Nat} {s : Mixed}
    (h : Pair.learn rank cap held width s = []) : step rank cap held width s = none := by
  apply step_none.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  unfold Quotient.evidence Quotient.summarize at used
  obtain ⟨offer,inScan,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨b,test,_⟩ := List.mem_map.mp seen
  have clause := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp test).2).1
  have inEvidence : deny offer.1 (false,!b) ∈ (Quotient.evidence rank cap held width s).1 := by
    unfold Quotient.evidence Quotient.summarize
    exact List.mem_flatMap.mpr ⟨offer,inScan,clause⟩
  rw [Quotient.denials_eq,h] at inEvidence
  exact List.not_mem_nil inEvidence

theorem advance_names (rank cap held width : Nat) (s : Mixed) :
    Split.candidates (advance rank cap held width s) ⊆ Split.candidates s := by
  cases h : step rank cap held width s with
  | none => rw [advance,h,Option.getD_none]
  | some t =>
    rw [advance,h,Option.getD_some,(step_output h).1]
    exact Quotient.run_names_subset ..

theorem frame_width (rank cap held width : Nat) (s : Mixed) (w : Nat) (room : 2 ≤ w)
    (before : ∀ r ∈ s.2,r.length ≤ w) : ∀ r ∈ (Quotient.run rank cap held width s).2,r.length ≤ w := by
  let p := prepare rank cap held width s
  unfold Quotient.run
  change ∀ r ∈ HornPair.clean (SignedPropagationSubstitution.rewrite (ProjectionWidth.CommonQuotient.lookup p.2) p.1.2),
    r.length ≤ w
  apply HornPair.clean_width
  apply SignedPropagationSubstitution.rewrite_width
  intro r hr
  change r ∈ s.2 ++ (evidence rank cap held width s).1 at hr
  rw [denials_eq] at hr
  rcases List.mem_append.mp hr with old | new
  · exact before r old
  · exact (Pair.learned_binary rank cap held width s r new).le.trans room

theorem board_rows (rank cap held width : Nat) (s : Mixed) :
    (Quotient.run rank cap held width s).1.length ≤ s.1.length := by
  let p := prepare rank cap held width s
  let raw := s.1.map (renameRow p.2)
  unfold Quotient.run
  change (AffineRows.normalize (XORSAT.labels raw) raw).length ≤ s.1.length
  exact (AffineRows.normalize_length ..).trans_eq (List.length_map _)

theorem frame_rows (rank cap held width : Nat) (s : Mixed) :
    (Quotient.run rank cap held width s).2.length ≤ s.2.length + fuel s * fuel s * 4 := by
  let p := prepare rank cap held width s
  let src := s.2 ++ (evidence rank cap held width s).1
  let m := ProjectionWidth.CommonQuotient.lookup p.2
  unfold Quotient.run
  change (HornPair.clean (SignedPropagationSubstitution.rewrite m src)).length ≤ _
  have h : (SignedPropagationSubstitution.rewrite m src).length ≤ src.length := by
    unfold SignedPropagationSubstitution.rewrite
    exact (List.length_filter_le ..).trans_eq (List.length_map _)
  rw [HornPair.clean,List.length_map]
  refine h.trans ?_
  simp only [src,denials_eq,List.length_append,fuel]
  exact Nat.add_le_add_left (Pair.learned_count rank cap held width s) _

theorem board_width (rank cap held width : Nat) (s : Mixed) :
    ∀ e ∈ (Quotient.run rank cap held width s).1,e.vars.length ≤ fuel s := by
  let p := prepare rank cap held width s
  let raw := s.1.map (renameRow p.2)
  intro e used
  have listed : e ∈ AffineRows.normalize (XORSAT.labels raw) raw := by
    unfold Quotient.run at used
    exact used
  have nodup := (AffineRows.normalize_board (XORSAT.labels raw) raw e listed).nodup (XORSAT.nodup_labels raw)
  have within : e.vars.toFinset ⊆ (Split.candidates s).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (Quotient.run_names_subset rank cap held width s
      (Split.mem_candidates.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,used,List.mem_toFinset.mp hv⟩))))
  simpa only [List.toFinset_card_of_nodup nodup,
    List.toFinset_card_of_nodup (show (Split.candidates s).Nodup from List.nodup_dedup _),fuel]
    using Finset.card_le_card within

abbrev State := Bool × Mixed

def tick (rank cap held width : Nat) (p : State) : State :=
  if p.1 then p else
    match step rank cap held width p.2 with
    | none => (true,p.2)
    | some t => (false,t)

private theorem tick_projection (rank cap held width : Nat) (p : State)
    (done : p.1 = true → step rank cap held width p.2 = none) :
    (tick rank cap held width p).2 = advance rank cap held width p.2 ∧
      ((tick rank cap held width p).1 = true → step rank cap held width (tick rank cap held width p).2 = none) := by
  rcases p with ⟨b,s⟩
  cases b
  · cases h : step rank cap held width s <;> simp [tick,advance,h]
  · have h := done rfl
    simp [tick,advance,h]

theorem tick_iterate_projection (rank cap held width k : Nat) (s : Mixed) :
    let p := (tick rank cap held width)^[k] (false,s)
    p.2 = (advance rank cap held width)^[k] s ∧
      (p.1 = true → step rank cap held width p.2 = none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have turn := tick_projection rank cap held width _ ih.2
    exact ⟨turn.1.trans (congrArg (advance rank cap held width) ih.1),turn.2⟩

def run (rank cap held width : Nat) (s : Mixed) : Mixed :=
  ((tick rank cap held width)^[fuel s] (false,s)).2

theorem run_eq_close (rank cap held width : Nat) (s : Mixed) :
    run rank cap held width s = close rank cap held width s :=
  (tick_iterate_projection rank cap held width (fuel s) s).1

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Quotient.attempt rank cap held width (run rank cap held width s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Quotient.solveCNF rank cap held width f).orElse fun _ => attempt rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  rw [attempt,run_eq_close] at h
  exact (Quotient.attempt_exact h).trans (close_sat ..)

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases prev : Quotient.solveCNF rank cap held width f with
  | none =>
    rw [prev,Option.orElse_none] at h
    exact (attempt_exact h).trans (Raw.decode_sat f)
  | some a =>
    rw [prev,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Quotient.solve_cnf_exact prev

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Quotient.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  rw [solveCNF,h,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure
