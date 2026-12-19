import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGround

/-! Repeat the joint pin pass after updating the ordinary frame. Strict scope descent bounds the passes. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 500000
attribute [local irreducible] plan

def advance (p : Mixed × Clause Nat) : Mixed :=
  if p.2.isEmpty then p.1 else rewrite p.1 p.2

def step (s : Mixed) : Mixed := advance (s,plan s)

def fuel (s : Mixed) : Nat := (XORSAT.labels s.1).length

def close (s : Mixed) : Mixed := (step^[fuel s]) s

theorem labels_after_rewrite {s : Mixed} {ps : Clause Nat} {v : Nat} :
    v ∈ XORSAT.labels (rewrite s ps).1 ↔ v ∈ XORSAT.labels s.1 ∧ ¬ ∃ b : Bool, (v,b) ∈ ps := by
  constructor
  · intro seen
    obtain ⟨newRow,used,label⟩ := XORSAT.mem_labels.mp seen
    change newRow ∈ s.1.map (reduceRow ps) at used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨prior,free⟩ := (reduce_row_support ps row v).mp label
    exact ⟨XORSAT.mem_labels.mpr ⟨row,hr,prior⟩,free⟩
  · rintro ⟨seen,free⟩
    obtain ⟨row,hr,prior⟩ := XORSAT.mem_labels.mp seen
    exact XORSAT.mem_labels.mpr ⟨reduceRow ps row,List.mem_map_of_mem hr,
      (reduce_row_support ps row v).mpr ⟨prior,free⟩⟩

theorem step_labels_subset (s : Mixed) : XORSAT.labels (step s).1 ⊆ XORSAT.labels s.1 := by
  cases h : plan s with
  | nil => simp [step,advance,h]
  | cons l ls =>
    intro v hv
    exact (labels_after_rewrite.mp (by simpa only [step,advance,h,List.isEmpty_cons,
      Bool.false_eq_true,ite_false] using hv)).1

theorem step_decreases {s : Mixed} (active : plan s ≠ []) : fuel (step s) < fuel s := by
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ active
  have live := ((plan_exact s l).mp used).1
  have formula : step s = rewrite s (plan s) := by
    cases hp : plan s with
    | nil => exact (active hp).elim
    | cons p ps => simp [step,advance,hp]
  have removed : l.1 ∉ XORSAT.labels (step s).1 := by
    rw [formula]
    exact fun h => (labels_after_rewrite.mp h).2 ⟨l.2,used⟩
  have left : XORSAT.labels (step s).1 ⊆ (XORSAT.labels s.1).erase l.1 := by
    intro v hv
    have neq : v ≠ l.1 := fun eq => removed (eq ▸ hv)
    exact (List.mem_erase_of_ne neq).mpr (step_labels_subset s hv)
  have size := (XORSAT.nodup_labels (step s).1).length_le_of_subset left
  rw [List.length_erase_of_mem live] at size
  have nonempty := List.length_pos_of_mem live
  change (XORSAT.labels (step s).1).length < (XORSAT.labels s.1).length
  omega

theorem step_fixed (s : Mixed) : step s = s ↔ plan s = [] := by
  constructor
  · intro same
    by_contra active
    exact (Nat.lt_irrefl _ (same ▸ step_decreases active))
  · intro done
    simp [step,advance,done]

theorem step_exact (s : Mixed) (a : Nat → Bool) :
    (step s).1.Holds a ∧ (step s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  cases report : plan s with
  | nil => simp [step,advance,report]
  | cons l ls =>
    simpa only [step,advance,report,List.isEmpty_cons,Bool.false_eq_true,ite_false,ground] using
      ground_exact s a

theorem iterate_exact (s : Mixed) (j : Nat) (a : Nat → Bool) :
    ((step^[j]) s).1.Holds a ∧ ((step^[j]) s).2.eval a = true ↔
      s.1.Holds a ∧ s.2.eval a = true := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem step_binary {s : Mixed} (thin : ProjectedPins.Binary s.2) : ProjectedPins.Binary (step s).2 := by
  cases report : plan s with
  | nil => simpa [step,advance,report] using thin
  | cons l ls =>
    simpa only [step,advance,report,List.isEmpty_cons,Bool.false_eq_true,ite_false] using
      rewrite_binary thin (l :: ls)

theorem iterate_binary {s : Mixed} (thin : ProjectedPins.Binary s.2) (j : Nat) :
    ProjectedPins.Binary ((step^[j]) s).2 := by
  induction j with
  | zero => exact thin
  | succ j ih => rw [Function.iterate_succ_apply']; exact step_binary ih

theorem fixed_within_fuel (s : Mixed) (rounds : Nat) (enough : fuel s ≤ rounds) :
    plan ((step^[rounds]) s) = [] := by
  induction rounds generalizing s with
  | zero =>
    change plan s = []
    by_contra active
    have less := step_decreases active
    omega
  | succ rounds ih =>
    by_cases stable : plan s = []
    · simpa only [Function.iterate_fixed ((step_fixed s).mpr stable)] using stable
    · rw [Function.iterate_succ_apply]
      apply ih
      have less := step_decreases stable
      omega

theorem close_fixed (s : Mixed) : plan (close s) = [] := fixed_within_fuel s _ le_rfl

theorem close_idempotent (s : Mixed) : close (close s) = close s :=
  Function.iterate_fixed ((step_fixed _).mpr (close_fixed s)) _

theorem close_exact (s : Mixed) (a : Nat → Bool) :
    (close s).1.Holds a ∧ (close s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true :=
  iterate_exact s (fuel s) a

def prepare (s : Mixed) : Mixed := close (LocalRank.project s [])

theorem prepare_sat (s : Mixed) : Satisfiable (prepare s) ↔ Satisfiable s :=
  (exists_congr (close_exact (LocalRank.project s []))).trans (BeforePhases.project_sat s [])

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Saturation.attempt rank cap held width (prepare s)

theorem attempt_mixed_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Saturation.attempt_exact hit).trans (prepare_sat s)

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat f)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width f).orElse fun _ => ContextGround.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases first : attempt rank cap held width f with
  | none => exact ContextGround.solve_cnf_exact (by simpa only [solveCNF,first,Option.orElse_none] using hit)
  | some found =>
    have same : found = b := by simpa only [solveCNF,first,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_exact first

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (old : ContextGround.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  cases first : attempt rank cap held width f with
  | none => simp only [solveCNF,first,Option.orElse_none,old]
  | some found =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact first).trans (ContextGround.solve_cnf_exact old).symm)
    simp only [solveCNF,first,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed
