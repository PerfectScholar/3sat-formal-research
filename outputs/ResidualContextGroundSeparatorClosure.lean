import ResidualContextGroundSeparatorFeedbackNative

/-! Repeat exact separator feedback while the actual binary representation shrinks. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Function
open PhaseJoin
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 850000
attribute [local irreducible] Feedback.solveDecoded Split.solveCNF Raw.decode compressAt Factor.ground

abbrev encoding := encPair XORSAT.encoding encCNF

def bits (s : Mixed) : Nat := (encoding s).length

def smaller (s t : Mixed) : Option Mixed := if bits t < bits s then some t else none

theorem smaller_hit {s t out : Mixed} :
    smaller s t = some out ↔ out = t ∧ bits out < bits s := by
  by_cases shorter : bits t < bits s
  · constructor
    · intro h
      have same : t = out := by simpa only [smaller,shorter,ite_true,Option.some.injEq] using h
      exact ⟨same.symm,same ▸ shorter⟩
    · rintro ⟨rfl,_⟩
      simp only [smaller,shorter,ite_true]
  · constructor
    · simp [smaller,shorter]
    · rintro ⟨rfl,h⟩
      exact (shorter h).elim

theorem smaller_none {s t : Mixed} : smaller s t = none ↔ bits s ≤ bits t := by
  unfold smaller
  split <;> simp_all

def trial (rank cap held width : Nat) (q : Query) : Option Mixed :=
  let t := compressAt rank cap held width q
  (smaller q.1 (Factor.ground t)).orElse fun _ => smaller q.1 t

def step (rank cap held width : Nat) (s : Mixed) : Option Mixed :=
  (smaller s (Factor.ground s)).orElse fun _ =>
    (Split.candidates s).findSome? fun v => trial rank cap held width (s,v)

def advance (rank cap held width : Nat) (s : Mixed) : Mixed :=
  (step rank cap held width s).getD s

def close (rank cap held width : Nat) (s : Mixed) : Mixed :=
  (advance rank cap held width)^[bits s] s

private theorem ground_sat (s : Mixed) : Satisfiable (Factor.ground s) ↔ Satisfiable s :=
  exists_congr (Factor.ground_exact s)

theorem trial_exact {rank cap held width : Nat} {q : Query} {out : Mixed}
    (hit : trial rank cap held width q = some out) :
    bits out < bits q.1 ∧ (Satisfiable out ↔ Satisfiable q.1) := by
  let t := compressAt rank cap held width q
  change ((smaller q.1 (Factor.ground t)).orElse fun _ => smaller q.1 t) = some out at hit
  cases first : smaller q.1 (Factor.ground t) with
  | none =>
    rw [first,Option.orElse_none] at hit
    obtain ⟨rfl,descends⟩ := smaller_hit.mp hit
    exact ⟨descends,compress_sat ..⟩
  | some found =>
    rw [first,Option.orElse_some,Option.some.injEq] at hit
    subst found
    obtain ⟨rfl,descends⟩ := smaller_hit.mp first
    exact ⟨descends,(ground_sat t).trans (compress_sat ..)⟩

theorem step_exact {rank cap held width : Nat} {s t : Mixed}
    (hit : step rank cap held width s = some t) :
    bits t < bits s ∧ (Satisfiable t ↔ Satisfiable s) := by
  rw [step] at hit
  cases first : smaller s (Factor.ground s) with
  | none =>
    rw [first,Option.orElse_none] at hit
    obtain ⟨v,_,localHit⟩ := List.exists_of_findSome?_eq_some hit
    exact trial_exact (q := (s,v)) localHit
  | some found =>
    rw [first,Option.orElse_some,Option.some.injEq] at hit
    subst found
    obtain ⟨rfl,descends⟩ := smaller_hit.mp first
    exact ⟨descends,ground_sat s⟩

theorem step_none {rank cap held width : Nat} {s : Mixed} : step rank cap held width s = none ↔
    bits s ≤ bits (Factor.ground s) ∧ ∀ v ∈ Split.candidates s,
      bits s ≤ bits (compressAt rank cap held width (s,v)) ∧
      bits s ≤ bits (Factor.ground (compressAt rank cap held width (s,v))) := by
  unfold step
  cases h : smaller s (Factor.ground s) with
  | some t =>
    have no : ¬ bits s ≤ bits (Factor.ground s) := Nat.not_le_of_gt (by
      obtain ⟨eq,b⟩ := smaller_hit.mp h
      exact eq ▸ b)
    simp [no]
  | none =>
    have enough := smaller_none.mp h
    simp only [Option.orElse_none,enough,true_and,List.findSome?_eq_none_iff]
    apply forall_congr'
    intro v
    apply forall_congr'
    intro _
    let t := compressAt rank cap held width (s,v)
    change ((smaller s (Factor.ground t)).orElse fun _ => smaller s t) = none ↔
      bits s ≤ bits t ∧ bits s ≤ bits (Factor.ground t)
    cases h' : smaller s (Factor.ground t) with
    | none =>
      have enough' := smaller_none.mp h'
      simp only [Option.orElse_none,smaller_none,enough',and_true]
    | some t' =>
      obtain ⟨eq,b⟩ := smaller_hit.mp h'
      have no : ¬ bits s ≤ bits (Factor.ground t) := Nat.not_le_of_gt (eq ▸ b)
      simp [no]

theorem advance_spec (rank cap held width : Nat) (s : Mixed) :
    bits (advance rank cap held width s) ≤ bits s ∧
      (Satisfiable (advance rank cap held width s) ↔ Satisfiable s) := by
  cases h : step rank cap held width s with
  | none => simp [advance,h]
  | some t =>
    obtain ⟨shorter,exactly⟩ := step_exact h
    simpa only [advance,h,Option.getD_some] using And.intro (Nat.le_of_lt shorter) exactly

theorem iterate_spec (rank cap held width k : Nat) (s : Mixed) :
    let out := (advance rank cap held width)^[k] s
    bits out ≤ bits s ∧ (Satisfiable out ↔ Satisfiable s) := by
  induction k with
  | zero => exact ⟨le_rfl,Iff.rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have one := advance_spec rank cap held width ((advance rank cap held width)^[k] s)
    exact ⟨one.1.trans ih.1,one.2.trans ih.2⟩

private theorem frozen {rank cap held width : Nat} {s : Mixed}
    (h : step rank cap held width s = none) (k : Nat) : (advance rank cap held width)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,advance,h]; rfl

theorem saturation_of_fuel (rank cap held width k : Nat) (s : Mixed) (budget : bits s ≤ k) :
    step rank cap held width ((advance rank cap held width)^[k] s) = none := by
  induction k generalizing s with
  | zero =>
    change step rank cap held width s = none
    cases h : step rank cap held width s with
    | none => rfl
    | some t =>
      have drop := (step_exact h).1
      omega
  | succ k ih =>
    cases h : step rank cap held width s with
    | none => rw [frozen h,h]
    | some t =>
      have drop := (step_exact h).1
      rw [Function.iterate_succ_apply,advance,h,Option.getD_some]
      exact ih t (by omega)

theorem close_sat (rank cap held width : Nat) (s : Mixed) :
    Satisfiable (close rank cap held width s) ↔ Satisfiable s :=
  (iterate_spec rank cap held width (bits s) s).2

theorem close_fixed (rank cap held width : Nat) (s : Mixed) :
    step rank cap held width (close rank cap held width s) = none :=
  saturation_of_fuel rank cap held width (bits s) s le_rfl

theorem close_idempotent (rank cap held width : Nat) (s : Mixed) :
    close rank cap held width (close rank cap held width s) = close rank cap held width s :=
  frozen (close_fixed rank cap held width s) _

abbrev State := Bool × Mixed

def tick (rank cap held width : Nat) (state : State) : State :=
  if state.1 then state else
    match step rank cap held width state.2 with
    | none => (true,state.2)
    | some t => (false,t)

theorem tick_projection (rank cap held width : Nat) (state : State)
    (done : state.1 = true → step rank cap held width state.2 = none) :
    (tick rank cap held width state).2 = advance rank cap held width state.2 ∧
      ((tick rank cap held width state).1 = true → step rank cap held width (tick rank cap held width state).2 = none) := by
  rcases state with ⟨b,s⟩
  cases b
  · cases one : step rank cap held width s with
    | none => simp [tick,advance,one]
    | some t => simp [tick,advance,one]
  · have fixed := done rfl
    simp [tick,advance,fixed]

theorem tick_iterate_projection (rank cap held width k : Nat) (s : Mixed) :
    let state := (tick rank cap held width)^[k] (false,s)
    state.2 = (advance rank cap held width)^[k] s ∧
      (state.1 = true → step rank cap held width state.2 = none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have p := tick_projection rank cap held width _ ih.2
    exact ⟨p.1.trans (congrArg (advance rank cap held width) ih.1),p.2⟩

def run (rank cap held width : Nat) (s : Mixed) : Mixed :=
  ((tick rank cap held width)^[bits s] (false,s)).2

theorem run_eq_close (rank cap held width : Nat) (s : Mixed) :
    run rank cap held width s = close rank cap held width s :=
  (tick_iterate_projection rank cap held width (bits s) s).1

def solveDecoded (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Feedback.solveDecoded rank cap held width s).orElse fun _ =>
    Feedback.solveDecoded rank cap held width (run rank cap held width s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (solveDecoded rank cap held width (Raw.decode f)).orElse fun _ => Split.solveCNF rank cap held width f

theorem solve_decoded_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : solveDecoded rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  unfold solveDecoded at h
  cases old : Feedback.solveDecoded rank cap held width s with
  | none =>
    rw [old,Option.orElse_none,run_eq_close] at h
    exact (Feedback.solve_decoded_exact h).trans (close_sat ..)
  | some a =>
    rw [old,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Feedback.solve_decoded_exact old

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at h
  cases now : solveDecoded rank cap held width (Raw.decode f) with
  | none =>
    rw [now,Option.orElse_none] at h
    exact Split.solve_cnf_exact h
  | some a =>
    rw [now,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact (solve_decoded_exact now).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Feedback.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  unfold Feedback.solveCNF at h
  unfold solveCNF solveDecoded
  cases old : Feedback.solveDecoded rank cap held width (Raw.decode f) with
  | some a => simpa only [old,Option.orElse_some] using h
  | none =>
    rw [old,Option.orElse_none] at h
    simp only [Option.orElse_none]
    rw [run_eq_close]
    cases now : Feedback.solveDecoded rank cap held width (close rank cap held width (Raw.decode f)) with
    | none => simpa only [Option.orElse_none] using h
    | some a =>
      rw [Option.orElse_some,Option.some.injEq]
      have current : a = true ↔ f.Satisfiable := (Feedback.solve_decoded_exact now).trans
        ((close_sat rank cap held width (Raw.decode f)).trans (Raw.decode_sat f))
      exact Bool.eq_iff_iff.mpr (current.trans (Split.solve_cnf_exact h).symm)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure
