
import ResidualAffineDenialOrbitPeriodReclassifyMeasure

/-! A shorter quotient is recompiled, so kernels that become parallel can
share a bank on the next pass. Canonical rows use a fixed input vocabulary. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (Covered)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

abbrev State := Bool × Query

def names (q : Query) : List Nat := XORSAT.labels q.2.flatten

def normalize (ns : List Nat) (q : Query) : Query :=
  (q.1,q.2.map (List.map (AffineRows.canonical ns)))

def advanceUsing (reduce : Query → Query) (ns : List Nat) (q : Query) : State :=
  let next := reduce q
  if next.2.length < q.2.length then (false,normalize ns next) else (true,q)

def tickUsing (reduce : Query → Query) (ns : List Nat) (s : State) : State :=
  if s.1 then s else advanceUsing reduce ns s.2

def sweepUsing (reduce : Query → Query) (q : Query) : State :=
  (tickUsing reduce (names q))^[q.2.length+1] (false,q)

def closeUsing (reduce : Query → Query) (q : Query) : Query := (sweepUsing reduce q).2

def runUsing (reduce : Query → Query) (q : Query) : Option Bool :=
  let out := closeUsing reduce q
  if out.2.length < q.2.length then onReduced out else none

abbrev advance := advanceUsing reduced
abbrev tick := tickUsing reduced
abbrev sweep := sweepUsing reduced
abbrev close := closeUsing reduced
abbrev run := runUsing reduced

def finish (q : Query) : Option Bool := (run q).orElse fun _ => PeriodQuotient.finish q

def Scoped (ns : List Nat) (q : Query) : Prop := ∀ d ∈ q.2, Covered ns.toFinset d

def BoundedWidth (k : Nat) (q : Query) : Prop := ∀ d ∈ q.2, d.length ≤ k

def FixedUsing (reduce : Query → Query) (s : State) : Prop :=
  s.1 = true ∧ ¬ (reduce s.2).2.length < s.2.2.length

abbrev Fixed := FixedUsing reduced

theorem names_scoped (q : Query) : Scoped (names q) q := by
  intro d hd e he v hv
  exact List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,List.mem_flatten.mpr ⟨d,hd,he⟩,hv⟩)

theorem normalize_scoped (ns : List Nat) (q : Query) : Scoped ns (normalize ns q) := by
  intro d hd e he v hv
  obtain ⟨d',_,rfl⟩ := List.mem_map.mp hd
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  exact List.mem_toFinset.mpr (List.mem_filter.mp hv).1

theorem normalize_exact {ns : List Nat} (unique : ns.Nodup) {q : Query}
    (scope : Scoped ns q) : SAT (normalize ns q) ↔ SAT q := by
  apply exists_congr
  intro a
  change (q.1.Holds a ∧ ∀ d ∈ q.2.map (List.map (AffineRows.canonical ns)), ¬ AffineSystem.Holds d a) ↔
    q.1.Holds a ∧ ∀ d ∈ q.2, ¬ d.Holds a
  simp only [List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro d hd
  apply not_congr
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall₂_congr fun e he => AffineRows.canonical_eval e unique
    (fun _ hv => List.mem_toFinset.mp (scope d hd e he _ hv)) a

theorem tickUsing_exact {reduce : Query → Query}
    (sound : ∀ q, SAT (reduce q) ↔ SAT q) {ns : List Nat}
    (preserves : ∀ q, Scoped ns q → Scoped ns (reduce q)) (unique : ns.Nodup)
    {s : State} (scope : Scoped ns s.2) : SAT (tickUsing reduce ns s).2 ↔ SAT s.2 := by
  unfold tickUsing
  split
  · rfl
  · unfold advanceUsing
    dsimp only []
    split
    · exact (normalize_exact unique (preserves _ scope)).trans (sound _)
    · rfl

theorem tickUsing_scoped {reduce : Query → Query} {ns : List Nat} {s : State}
    (ok : Scoped ns s.2) : Scoped ns (tickUsing reduce ns s).2 := by
  unfold tickUsing
  split
  · exact ok
  · unfold advanceUsing
    dsimp only []
    split
    · exact normalize_scoped _ _
    · exact ok

theorem tickUsing_board {reduce : Query → Query} (board : ∀ q, (reduce q).1 = q.1)
    (ns : List Nat) (s : State) : (tickUsing reduce ns s).2.1 = s.2.1 := by
  unfold tickUsing
  split
  · rfl
  · unfold advanceUsing
    dsimp only []
    split
    · exact board _
    · rfl

theorem tickUsing_count (reduce : Query → Query) (ns : List Nat) (s : State) :
    (tickUsing reduce ns s).2.2.length ≤ s.2.2.length := by
  unfold tickUsing
  split
  · exact le_rfl
  · unfold advanceUsing
    dsimp only []
    split
    · rename_i less
      exact (by simpa only [normalize,List.length_map] using less.le)
    · exact le_rfl

theorem tickUsing_width {reduce : Query → Query} {ns : List Nat} {s : State} {k : Nat}
    (bounded : ∀ q, BoundedWidth k q → BoundedWidth k (reduce q))
    (ok : BoundedWidth k s.2) : BoundedWidth k (tickUsing reduce ns s).2 := by
  unfold tickUsing
  split
  · exact ok
  · unfold advanceUsing
    dsimp only []
    split
    · intro d used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      simpa only [List.length_map] using bounded _ ok r hr
    · exact ok

theorem fixed_after_using (reduce : Query → Query) (ns : List Nat) (fuel : Nat)
    {q : Query} (plenty : q.2.length < fuel) : FixedUsing reduce ((tickUsing reduce ns)^[fuel] (false,q)) := by
  induction fuel generalizing q with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases gain : (reduce q).2.length < q.2.length
    · have jump : tickUsing reduce ns (false,q) = (false,normalize ns (reduce q)) := by
        simp [tickUsing,advanceUsing,gain]
      rw [jump]
      apply ih
      simp only [normalize,List.length_map]
      omega
    · have jump : tickUsing reduce ns (false,q) = (true,q) := by simp [tickUsing,advanceUsing,gain]
      have stable : tickUsing reduce ns ((true,q) : State) = (true,q) := by simp [tickUsing]
      rw [jump,Function.iterate_fixed stable]
      exact ⟨rfl,gain⟩

theorem closeUsing_fixed (reduce : Query → Query) (q : Query) :
    ¬ (reduce (closeUsing reduce q)).2.length < (closeUsing reduce q).2.length :=
  (fixed_after_using reduce (names q) (q.2.length+1) (Nat.lt_succ_self _)).2

theorem tick_exact {ns : List Nat} (unique : ns.Nodup) {s : State} (scope : Scoped ns s.2) :
    SAT (tick ns s).2 ↔ SAT s.2 :=
  tickUsing_exact reduced_sat (fun _ => reduced_scope) unique scope

theorem tick_scoped {ns : List Nat} {s : State} (ok : Scoped ns s.2) : Scoped ns (tick ns s).2 :=
  tickUsing_scoped ok

theorem tick_board (ns : List Nat) (s : State) : (tick ns s).2.1 = s.2.1 :=
  tickUsing_board (reduce := reduced) (fun _ => rfl) ns s

theorem tick_count (ns : List Nat) (s : State) : (tick ns s).2.2.length ≤ s.2.2.length :=
  tickUsing_count reduced ns s

theorem tick_width {ns : List Nat} {s : State} {k : Nat} (ok : BoundedWidth k s.2) :
    BoundedWidth k (tick ns s).2 :=
  tickUsing_width (fun _ => reduced_width) ok

theorem tick_from_fixed {ns : List Nat} {s : State} (fixed : Fixed s) : tick ns s = s := by
  simp [tickUsing,fixed.1]

theorem fixed_after (ns : List Nat) (fuel : Nat) {q : Query} (plenty : q.2.length < fuel) :
    Fixed ((tick ns)^[fuel] (false,q)) :=
  fixed_after_using reduced ns fuel plenty

theorem close_fixed (q : Query) : ¬ (reduced (close q)).2.length < (close q).2.length :=
  closeUsing_fixed reduced q

theorem close_period_free (q : Query) {t : Table} (inBank : t ∈ OrderedOverlap.compileBanks (close q))
    (nonempty : t.2 ≠ []) {v : Word} : ¬ Period t.1.length t.2 v :=
  no_decrease_period_free (close_fixed q) inBank nonempty

theorem closeUsing_exact {reduce : Query → Query} (sound : ∀ q, SAT (reduce q) ↔ SAT q)
    (preserves : ∀ ns q, Scoped ns q → Scoped ns (reduce q)) (q : Query) :
    SAT (closeUsing reduce q) ↔ SAT q := by
  have pass (i : Nat) :
      Scoped (names q) (((tickUsing reduce (names q))^[i] (false,q)).2) ∧
        (SAT (((tickUsing reduce (names q))^[i] (false,q)).2) ↔ SAT q) := by
    induction i with
    | zero => exact ⟨names_scoped q,Iff.rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨tickUsing_scoped ih.1,
        (tickUsing_exact sound (preserves _) (XORSAT.nodup_labels _) ih.1).trans ih.2⟩
  exact (pass _).2

theorem close_exact (q : Query) : SAT (close q) ↔ SAT q :=
  closeUsing_exact reduced_sat (fun _ _ => reduced_scope) q

theorem runUsing_exact {reduce : Query → Query} (sound : ∀ q, SAT (reduce q) ↔ SAT q)
    (preserves : ∀ ns q, Scoped ns q → Scoped ns (reduce q)) {q : Query} {b : Bool}
    (hit : runUsing reduce q = some b) : b = true ↔ SAT q := by
  unfold runUsing at hit
  dsimp only [] at hit
  split at hit
  · exact (onReduced_exact hit).trans (closeUsing_exact sound preserves q)
  · contradiction

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q :=
  runUsing_exact reduced_sat (fun _ _ => reduced_scope) hit

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases candidate : run q with
  | none => exact PeriodQuotient.finish_exact (by simpa only [finish,candidate,Option.orElse_none] using hit)
  | some v => exact run_exact (candidate.trans (by simpa only [finish,candidate,Option.orElse_some] using hit))

theorem finish_retains {q : Query} {b : Bool} (old : PeriodQuotient.finish q = some b) :
    finish q = some b := by
  cases candidate : run q with
  | none => simp [finish,candidate,old]
  | some v =>
    have eq : v = b := Bool.eq_iff_iff.mpr ((run_exact candidate).trans (PeriodQuotient.finish_exact old).symm)
    simp [finish,candidate,eq]

#print axioms closeUsing_fixed
#print axioms closeUsing_exact
#print axioms close_fixed
#print axioms close_period_free
#print axioms close_exact
#print axioms finish_exact
#print axioms finish_retains
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify
