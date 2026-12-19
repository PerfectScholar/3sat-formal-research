import ResidualAffinePhaseMaskSignedParallelSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact)
open AffineRelativeBasis (holds_append)

theorem shared_point_blocks {ts : Table} {a : Assignment}
    (common : ∀ t ∈ ts, t.1.Holds a) : fuseOnce ts = none := by
  have no : pick ts = none := (pick_none ts).mpr fun p used => by
    obtain ⟨x,y⟩ := choices_exact.mp used
    have hx := common p.1.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp x))
    have hy := common p.2.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp y))
    have hit : XORSAT.solve (p.1.1.1 ++ p.2.1.1) = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr ⟨hx,hy⟩⟩
    simp [eligible,compatible,hit]
  simp [fuseOnce,no]

theorem step_keeps_shared_point {ts : Table} {a : Assignment} {c : Row}
    (common : ∀ t ∈ ts, t.1.Holds a) (fail : c.eval a = false) :
    ∀ e ∈ step ts c, e.1.Holds a := by
  intro e used
  obtain ⟨F,hkey,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  obtain ⟨t,hit,rfl⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset hkey)
  rcases List.mem_append.mp hit with already | child
  · exact common t already
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp child).1
    exact (holds_append ..).mpr ⟨(deny_exact ..).mpr fail,common p hp⟩

theorem polish_of_fixed {cap : Nat} {ts : Table} (stable : fuseOnce ts = none) :
    polish cap ts = clip cap ts := by
  have incoming : tick cap (some (ts,true)) = checked cap ts false := by simp [tick,stable]
  have stopNone (bs : List Bool) : bs.foldl (fun st _ => tick cap st) none = none := by
    induction bs with
    | nil => rfl
    | cons _ bs ih => exact ih
  have stopDone (bs : List Bool) : bs.foldl (fun st _ => tick cap st) (some (ts,false)) = some (ts,false) := by
    induction bs with
    | nil => rfl
    | cons _ bs ih => exact ih
  have one : passes ts ≠ [] := by simp [passes]
  unfold polish
  cases h : passes ts with
  | nil => exact (one h).elim
  | cons _ bs =>
    rw [List.foldl_cons,incoming]
    unfold checked
    cases fit : clip cap ts with
    | none => simp only [Option.map_none,stopNone]
    | some out =>
      have eq : out = ts := by
        by_cases h : (encTable ts).length ≤ cap <;> simp_all [clip]
      subst out
      rw [Option.map_some,stopDone]
      rfl

private theorem clip_entry {cap : Nat} {ts out : Table} (hit : clip cap ts = some out) : out = ts := by
  unfold clip at hit
  split at hit
  · exact (Option.some.inj hit).symm
  · simp at hit

theorem bounded_same_of_common_failure {cap : Nat} {q : Query} {a : Assignment}
    (base : q.1.Holds a) (miss : ∀ c ∈ q.2, c.eval a = false) :
    bounded cap q = SignedCoverStream.bounded cap q := by
  have fold (f : CNF Nat) (state : Option Table)
      (fails : ∀ c ∈ f, c.eval a = false)
      (common : ∀ t, state = some t → ∀ row ∈ t, row.1.Holds a) :
      f.foldl (advance cap) state = f.foldl (SignedCoverStream.carry cap) state := by
    induction f generalizing state with
    | nil => rfl
    | cons c cs ih =>
      have g (ts : Table) (h : state = some ts) : ∀ t ∈ step ts c, t.1.Holds a :=
        step_keeps_shared_point (common ts h) (fails c List.mem_cons_self)
      have sync : advance cap state c = SignedCoverStream.carry cap state c := by
        cases h : state with
        | none => rfl
        | some ts => exact polish_of_fixed (shared_point_blocks (g ts h))
      rw [List.foldl_cons,List.foldl_cons,sync]
      apply ih (SignedCoverStream.carry cap state c) (fun r hr => fails r (List.mem_cons_of_mem _ hr))
      intro out took
      cases h : state with
      | none => simp [SignedCoverStream.carry,h] at took
      | some ts =>
        have clipHit : clip cap (step ts c) = some out := by simpa [SignedCoverStream.carry,h] using took
        have eq := clip_entry clipHit
        rw [eq]
        exact g ts h
  apply fold q.2 (clip cap (start q.1)) miss
  intro ts hit t used
  rw [clip_entry hit] at used
  have one : t = (q.1,1) := List.mem_singleton.mp used
  simpa only [one] using base

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel
