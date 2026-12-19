import ResidualSharedAffineDenialReplayNative

/-! Reuse a common denial tape and a separate left tape for every right partner. -/
namespace CanonicalResidual.AffinePairReplay

open Cslib.Logic.PL Cslib.Complexity
open AffineSharedElimination (scan replay lift)
open SharedAffineDenialReplay (Book Cut)
open XORSAT.Dense (Width)

abbrev System := XORSAT.Dense.System

def remainder (t : Cut) (q : System) : System := q.map (replay t.1)

def accepts (n : Nat) (t : Cut) (q : System) : Bool :=
  t.2 && XORSAT.Dense.decide ⟨n,remainder t q⟩

def under (b : Book) (t : Cut) (q : Clause Nat) : System :=
  remainder t (SharedAffineDenialReplay.pins b q)

def live (b : Book) (t left : Cut) (q : System) : Bool :=
  (b.2.1 && t.2) && accepts b.1 left q

set_option maxHeartbeats 1100000
attribute [local irreducible] SharedAffineDenialReplay.build SharedAffineDenialReplay.pins
  AffineSharedElimination.scan AffineSharedElimination.replay

theorem remainder_count (t : Cut) (q : System) : (remainder t q).length = q.length := List.length_map _

theorem remainder_append (t : Cut) (p q : System) :
    remainder t (p ++ q) = remainder t p ++ remainder t q := List.map_append ..

theorem remainder_width (n : Nat) (p q : System) : Width n (remainder (scan n p) q) := by
  intro e used
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp used
  exact (AffineSharedElimination.replay_width ..).trans (AffineSharedElimination.tape_length ..)

private theorem holds_remainder {n : Nat} {p q : System} (wp : Width n p) (wq : Width n q)
    {seed : List Bool} (len : seed.length = n) :
    XORSAT.Dense.Holds (remainder (scan n p) q) seed ↔ XORSAT.Dense.Holds q (lift (scan n p).1 seed) := by
  simp only [remainder,XORSAT.Dense.Holds,List.forall_mem_map]
  apply forall_congr' fun d => imp_congr_right fun used => ?_
  have replayed := AffineSharedElimination.replay_exact wp (wq d used) len
  have bit (e : XORSAT.Dense.Row) (s : List Bool) :
      XORSAT.Dense.dot e.coeffs s = e.rhs ↔ AffineSharedElimination.residual e s = false := by
    unfold AffineSharedElimination.residual
    cases XORSAT.Dense.dot e.coeffs s <;> cases e.rhs <;> decide
  rw [bit,bit,replayed]

theorem accepts_exact {n : Nat} {p q : System} (wp : Width n p) (wq : Width n q) :
    accepts n (scan n p) q = true ↔ XORSAT.Dense.Satisfiable n (p ++ q) := by
  simp only [accepts,Bool.and_eq_true_iff,XORSAT.Dense.decide_eq_true_iff,remainder_width,true_and]
  constructor
  · rintro ⟨cut,seed,len,onRemainder⟩
    have tl := AffineSharedElimination.tape_length n p
    have onLeft := (AffineSharedElimination.scan_lift_iff wp len).mpr cut
    have onRight := (holds_remainder wp wq len).mp onRemainder
    refine ⟨_,(AffineSharedElimination.lift_length (len.trans tl.symm)).trans tl,?_⟩
    simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using And.intro onLeft onRight
  · rintro ⟨seed,len,all⟩
    have both : XORSAT.Dense.Holds p seed ∧ XORSAT.Dense.Holds q seed := by
      simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using all
    have eq := AffineSharedElimination.scan_recovers wp len both.1
    exact ⟨(AffineSharedElimination.scan_lift_iff wp len).mp (eq.symm ▸ both.1),
      seed,len,(holds_remainder wp wq len).mpr (eq.symm ▸ both.2)⟩

theorem live_exact (f : XORSAT.System) {r p q : Clause Nat}
    (rc : SharedAffineDenialReplay.Covers f r) (pc : SharedAffineDenialReplay.Covers f p)
    (qc : SharedAffineDenialReplay.Covers f q) :
    let b := SharedAffineDenialReplay.build f
    let t := SharedAffineDenialReplay.condition b r
    live b t (scan b.1 (under b t p)) (under b t q) = true ↔
      ∃ a, f.Holds a ∧ r.eval a = false ∧ (p ++ q).eval a = false := by
  let b := SharedAffineDenialReplay.build f
  let t := SharedAffineDenialReplay.condition b r
  let ps := SharedAffineDenialReplay.pins b p
  let qs := SharedAffineDenialReplay.pins b q
  have covers : SharedAffineDenialReplay.Covers f (p ++ q) := by
    intro l used
    exact (List.mem_append.mp used).elim (pc l) (qc l)
  have wp : Width b.1 (remainder t ps) := remainder_width b.1 (SharedAffineDenialReplay.pins b r) ps
  have wq : Width b.1 (remainder t qs) := remainder_width b.1 (SharedAffineDenialReplay.pins b r) qs
  have merged : Width b.1 (remainder t (ps ++ qs)) :=
    remainder_width b.1 (SharedAffineDenialReplay.pins b r) (ps ++ qs)
  have first := accepts_exact wp wq
  have next := XORSAT.Dense.decide_eq_true_iff ⟨b.1,remainder t (ps ++ qs)⟩
  rw [and_iff_right merged,remainder_append] at next
  have equivalent := (SharedAffineDenialReplay.survives_exact f rc covers)
  change (b.2.1 && t.2 && accepts b.1 (scan b.1 (remainder t ps)) (remainder t qs)) = true ↔ _
  refine Iff.trans ?_ equivalent
  have combined : SharedAffineDenialReplay.pins b (p ++ q) = ps ++ qs := by
    simp only [SharedAffineDenialReplay.pins,List.map_append,ps,qs]
  change _ ↔ SharedAffineDenialReplay.survives b t (p ++ q) = true
  rw [SharedAffineDenialReplay.survives,combined]
  change _ ↔ ((b.2.1 && t.2) && XORSAT.Dense.decide ⟨b.1,remainder t (ps ++ qs)⟩) = true
  simp only [Bool.and_eq_true_iff,first,remainder_append,next]

end CanonicalResidual.AffinePairReplay
