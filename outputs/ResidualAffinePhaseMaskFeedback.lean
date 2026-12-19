import ResidualAffinePhaseMaskFeedbackShape

/-! Saturate shortening, implication absorption and exact singleton/pair fusion together. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open PairHalf

def step (q : Query) : Query :=
  Saturation.step (ImplicationAbsorption.compress (MinimumClause.normalize q))

theorem step_narrows (q : Query) : Narrows (step q).2 q.2 :=
  (Narrows.of_sublist (Saturation.step_sublist _)).trans
    ((compress_narrows _).trans (normalize_narrows q))

theorem step_keeps_normalized (q : Query) : (step q).2.Sublist (MinimumClause.normalize q).2 :=
  (Saturation.step_sublist _).trans (convert_sublist _ _)

theorem step_board {q : Query} {a : Assignment} (board : (step q).1.Holds a) : q.1.Holds a := by
  let compressed := ImplicationAbsorption.compress (MinimumClause.normalize q)
  have base : compressed.1.Holds a := by
    cases hit : Saturation.advance compressed with
    | none => simpa [step,compressed,Saturation.step,hit] using board
    | some next =>
      have onNext : next.1.Holds a := by simpa [step,compressed,Saturation.step,hit] using board
      rcases Saturation.advance_cases hit with ⟨rfl,_⟩ | ⟨h,_,rfl⟩
      · exact RankOneClosure.step_board onNext
      · exact ((PairHalf.holds_cons _ _ _).mp onNext).2
  exact ((holds_append ..).mp base).2

theorem normalize_fixed_of_same_board {q : Query}
    (same : ∀ a : Assignment, (step q).1.Holds a ↔ q.1.Holds a) :
    MinimumClause.normalize (step q) = step q := by
  apply minimal_fixed
  intro r hr
  obtain ⟨⟨a,base,off⟩,small⟩ := normalize_minimal q r ((step_keeps_normalized q).subset hr)
  exact ⟨⟨a,(same a).mpr base,off⟩,fun s law => small s (fun b hb => law b ((same b).mpr hb))⟩

/-- A further shortening requires a strict change to the affine model set. -/
theorem further_shortening_requires_knowledge {q : Query}
    (moved : MinimumClause.normalize (step q) ≠ step q) :
    ∃ a : Assignment, q.1.Holds a ∧ ¬ (step q).1.Holds a := by
  by_contra absent
  apply moved
  apply normalize_fixed_of_same_board
  exact fun a => ⟨step_board, fun base => by_contra fun missing => absent ⟨a,base,missing⟩⟩

theorem step_total (q : Query) : (step q).1.length + (step q).2.length ≤ q.1.length + q.2.length := by
  let short := MinimumClause.normalize q
  have folded := Saturation.step_total (ImplicationAbsorption.compress short)
  rw [compress_total] at folded
  exact folded.trans (Nat.add_le_add_left (normalize_narrows q).count_le _)

theorem step_scope (q : Query) : (step q).1 ⊆ q.1 ++ Saturation.pool q.2 := by
  let short := MinimumClause.normalize q
  let compressed := ImplicationAbsorption.compress short
  intro e he
  rcases List.mem_append.mp (Saturation.step_scope compressed he) with old | pair
  · rcases List.mem_append.mp (compress_scope short old) with base | graph
    · exact List.mem_append_left _ base
    · exact List.mem_append_right _ (pool_mono_literals (normalize_narrows q).literals graph)
  · have scope := ((compress_narrows short).trans (normalize_narrows q)).literals
    exact List.mem_append_right _ (pool_mono_literals scope pair)

theorem step_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (step q) a ↔ AffineUnitPropagation.Holds q a :=
  (Saturation.step_exact _ a).trans ((ImplicationAbsorption.compress_exact _ a).trans
    (MinimumClause.normalize_exact q a))

def Fixed (q : Query) : Prop :=
  MinimumClause.normalize q = q ∧ ImplicationAbsorption.compress q = q ∧ Saturation.Fixed q

private theorem fixed_of_mass {q : Query} (same : mass (step q).2 = mass q.2) : Fixed q := by
  let short := MinimumClause.normalize q
  let compressed := ImplicationAbsorption.compress short
  have h₀ : Narrows short.2 q.2 := normalize_narrows q
  have h₁ : Narrows compressed.2 short.2 := compress_narrows short
  have h₂ : Narrows (step q).2 compressed.2 := .of_sublist (Saturation.step_sublist compressed)
  have m₀ := h₀.mass_le
  have m₁ := h₁.mass_le
  have m₂ := h₂.mass_le
  have first : short = q := Prod.ext rfl (h₀.eq_of_mass (by omega))
  have second : compressed = short := compress_eq_of_body (h₁.eq_of_mass (by omega))
  have unchanged : (step q).2 = compressed.2 := h₂.eq_of_mass (by omega)
  have last : Saturation.step compressed = compressed := by
    by_contra moved
    have fewer := Saturation.step_short moved
    change (step q).2.length < compressed.2.length at fewer
    rw [unchanged] at fewer
    exact (Nat.lt_irrefl _) fewer
  have both := second.trans first
  exact ⟨first,by rw [← first]; exact second,by
    rw [← both]
    exact (Saturation.step_fixed _).mp last⟩

theorem step_fixed (q : Query) : step q = q ↔ Fixed q := by
  constructor
  · intro stays
    exact fixed_of_mass (by rw [stays])
  · rintro ⟨short,graph,pair⟩
    simp only [step,short,graph,(Saturation.step_fixed q).mpr pair]

theorem step_short {q : Query} (moved : step q ≠ q) : mass (step q).2 < mass q.2 := by
  have le := (step_narrows q).mass_le
  by_contra! ge
  exact moved ((step_fixed q).mpr (fixed_of_mass (Nat.le_antisymm le ge)))

theorem rounds_exact (q : Query) (a : Assignment) (i : Nat) :
    AffineUnitPropagation.Holds (step^[i] q) a ↔ AffineUnitPropagation.Holds q a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem rounds_scope (q : Query) (i : Nat) :
    (step^[i] q).1 ⊆ q.1 ++ Saturation.pool q.2 ∧ Narrows (step^[i] q).2 q.2 ∧
      (step^[i] q).1.length + (step^[i] q).2.length ≤ q.1.length + q.2.length := by
  induction i with
  | zero => exact ⟨fun _ h => List.mem_append_left _ h,.of_sublist (.refl _),le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_,(step_narrows _).trans ih.2.1,(step_total _).trans ih.2.2⟩
    intro e he
    rcases List.mem_append.mp (step_scope _ he) with old | new
    · exact ih.1 old
    · exact List.mem_append_right _ (pool_mono_literals ih.2.1.literals new)

theorem rounds_fixed (q : Query) (i : Nat) (fuel : mass q.2 ≤ i) : Fixed (step^[i] q) := by
  induction i generalizing q with
  | zero =>
    apply (step_fixed q).mp
    by_contra moved
    have short := step_short moved
    omega
  | succ i ih =>
    by_cases stable : step q = q
    · simpa [Function.iterate_fixed stable] using (step_fixed q).mp stable
    · rw [Function.iterate_succ_apply]
      have short := step_short stable
      exact ih _ (by omega)

abbrev State := Query × Bool

def tick (s : State) : State :=
  if s.2 then s else
    let q := step s.1
    (q, !decide (mass q.2 < mass s.1.2))

theorem tick_sound (s : State) (stopped : s.2 = true → Fixed s.1) :
    (tick s).1 = step s.1 ∧ ((tick s).2 = true → Fixed (tick s).1) := by
  obtain ⟨q,flag⟩ := s
  cases flag with
  | true => exact ⟨((step_fixed q).mpr (stopped rfl)).symm,stopped⟩
  | false =>
    change step q = step q ∧ (!decide (mass (step q).2 < mass q.2) = true → Fixed (step q))
    refine ⟨rfl,fun halted => ?_⟩
    have notShort : ¬ mass (step q).2 < mass q.2 := by simpa using halted
    have unchanged : step q = q := by_contra (fun moved => notShort (step_short moved))
    rw [unchanged]
    exact (step_fixed q).mp unchanged

theorem tick_rounds (q : Query) (i : Nat) :
    (tick^[i] (q,false)).1 = step^[i] q ∧
    ((tick^[i] (q,false)).2 = true → Fixed (tick^[i] (q,false)).1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨next,valid⟩ := tick_sound _ ih.2
    exact ⟨next.trans (congrArg step ih.1),valid⟩

def close (q : Query) : Query := (tick^[mass q.2] (q,false)).1

theorem close_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (close q) a ↔ AffineUnitPropagation.Holds q a := by
  rw [close,(tick_rounds q _).1]
  exact rounds_exact q a _

theorem close_fixed (q : Query) : Fixed (close q) := by
  rw [close,(tick_rounds q _).1]
  exact rounds_fixed q _ le_rfl

theorem close_at_fixed (q : Query) (i : Nat) (fits : i ≤ mass q.2) (fixed : Fixed (step^[i] q)) :
    close q = step^[i] q := by
  rw [close,(tick_rounds q _).1, ← Nat.sub_add_cancel fits,Function.iterate_add_apply]
  exact Function.iterate_fixed ((step_fixed _).mpr fixed) _

theorem close_idempotent (q : Query) : close (close q) = close q := by
  change (tick^[mass (close q).2] (close q,false)).1 = close q
  rw [(tick_rounds _ _).1,Function.iterate_fixed ((step_fixed _).mpr (close_fixed q))]

def solve (q : Query) : Option Bool :=
  (PlaneWords.solve (close q)).orElse (fun _ => MinimumClause.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases chosen : PlaneWords.solve (close q) with
  | none => exact MinimumClause.solve_exact (by simpa [solve,chosen] using hit)
  | some answer =>
    have result : answer = b := by simpa [solve,chosen] using hit
    subst b
    exact (PlaneWords.solve_exact chosen).trans (exists_congr (close_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : MinimumClause.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases candidate : PlaneWords.solve (close q) <;> simp [candidate,prior] at found
  | some answer =>
    have same : answer = true ↔ b = true := (solve_exact found).trans (MinimumClause.solve_exact prior).symm
    cases answer <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i verified
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp verified)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback
