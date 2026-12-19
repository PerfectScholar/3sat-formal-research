import ResidualAffineCoverGuardTrail

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_exact)
open DistinctSupports (support)
open Linear (Nonzero query Pins make_pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)

set_option maxRecDepth 12400
set_option maxHeartbeats 2500000

/-- The last (head) clause closes a live board. Suffixes precede it in
chronological order, so the final inequality saves the last added row. -/
structure RefutationTrace (f : CNF Nat) (h : Equations) (trace : CNF Nat) : Prop where
  included : trace ⊆ f
  distinct : trace.Nodup
  last : ∃ c past b,trace = c :: past ∧ Trail f h past b ∧ rank b (make c) = 0
  prefixBound : ∀ past : CNF Nat,past <:+ trace → (footprint past).card ≤ rank [] h + past.length
  terminal : (footprint trace).card + 1 ≤ rank [] h + trace.length
  refutes : ∀ a : Assignment,h.Holds a → ∃ c ∈ trace,(make c).Holds a

private theorem distinct_length {f seen : CNF Nat} (unique : seen.Nodup) (included : seen ⊆ f) :
    seen.length ≤ f.length := by
  classical
  have sub : seen.toFinset ⊆ f.toFinset := fun c h => List.mem_toFinset.mpr (included (List.mem_toFinset.mp h))
  rw [← List.toFinset_card_of_nodup unique]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem rank_refutation_trace {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    {h : Equations} (initial : XORSAT.Satisfiable h) (refuted : impossible (query f) h = true) :
    ∃ t : CNF Nat,RefutationTrace f h t := by
  have findTrace (fuel : Nat) {past : CNF Nat} {b : Equations} (walk : Trail f h past b)
      (budget : f.length + 1 ≤ past.length + fuel) : ∃ t : CNF Nat,RefutationTrace f h t := by
    induction fuel generalizing past b with
    | zero =>
      have spent := distinct_length (trail_clauses walk).1 (trail_clauses walk).2
      omega
    | succ fuel ih =>
      have bLive := trail_live initial walk
      have within : Entails b h := fun a on => ((trail_exact walk a).mp on).1
      have need : ¬ AffineCoverClosure.Stable (query f).2 b := by
        intro stable
        have safe := closed_alive within stable bLive
        rw [safe] at refuted
        contradiction
      obtain ⟨d,hd,dLive,dSmall⟩ := active_of_not_stable need
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      obtain ⟨a,aBoth⟩ := dLive
      obtain ⟨aBad,aOn⟩ := (holds_append ..).mp aBoth
      have fresh : c ∉ past := fun occurs => ((trail_exact walk a).mp aOn).2 c occurs aBad
      by_cases zero : rank b (make c) = 0
      · let trace := c :: past
        have listed : trace ⊆ f := fun r used => (List.mem_cons.mp used).elim
          (fun eq => eq.symm ▸ hc) (fun old => (trail_clauses walk).2 old)
        have unique : trace.Nodup := List.nodup_cons.mpr ⟨fresh,(trail_clauses walk).1⟩
        have forces := (rank_zero_iff ⟨a,aBoth⟩).mp zero
        have same (x y : Assignment) (bx : b.Holds x) (by_ : b.Holds y) :
            Pins (footprint trace) (relative x) y := by
          intro v seen
          rcases Finset.mem_union.mp seen with fromLast | old
          · have well := shape c hc
            exact ((make_pins well y).mp (forces y by_) v fromLast).trans
              (((make_pins well x).mp (forces x bx) v fromLast).symm)
          · exact trail_pins shape walk bx by_ v old
        have supportSmall := (footprint_rank (footprint_nonzero nz listed) bLive same).trans (trail_rank walk)
        have lastBound : (footprint trace).card + 1 ≤ rank [] h + trace.length := by
          change _ ≤ rank [] h + (past.length + 1)
          omega
        refine ⟨trace,⟨listed,unique,⟨c,past,b,rfl,walk,zero⟩,?_,lastBound,?_⟩⟩
        · intro r suffix
          rcases List.suffix_cons_iff.mp suffix with rfl | previous
          · exact Nat.le_trans (Nat.le_succ _) lastBound
          · exact trail_suffix_bound shape nz initial walk previous
        · intro x on
          by_contra none
          have avoid : Avoids trace x := fun r used off => none ⟨r,used,off⟩
          have before : b.Holds x := (trail_exact walk x).mpr ⟨on,fun r used => avoid r (by simp [trace,used])⟩
          exact avoid c (by simp [trace]) (forces x before)
      · have one : rank b (make c) = 1 := by omega
        obtain ⟨e,he⟩ := List.length_eq_one_iff.mp one
        have presentation : AffineRelativeBasis.Presents b (make c) [e] := by
          rw [← he]
          exact select_exact _ _
        have next := Trail.extend walk hc fresh ⟨a,aBoth⟩ one presentation
        exact ih next (by simp only [List.length_cons] at *; omega)
  exact findTrace (f.length + 1) (.start : Trail f h [] h) (by simp)

/-- In this range each nonempty subfamily of distinct clauses has at
least two variables per clause, plus one for its first component. -/
def ExpansionThrough (f : CNF Nat) (k : Nat) : Prop :=
  ∀ s : CNF Nat,s ⊆ f → s.Nodup → 0 < s.length → s.length ≤ k →
    2 * s.length + 1 ≤ (footprint s).card

theorem refutation_length_bound {f : CNF Nat} {h : Equations} {t : CNF Nat}
    {k : Nat} (positive : 0 < k) (cap : rank [] h ≤ k) (expand : ExpansionThrough f k)
    (found : RefutationTrace f h t) : t.length + 2 ≤ k := by
  have small : t.length < k := by
    by_contra notSmall
    let tail := t.drop (t.length - k)
    have count : tail.length = k := by
      change (t.drop (t.length - k)).length = k
      rw [List.length_drop]
      omega
    have earlier : tail <:+ t := ⟨t.take (t.length - k),List.take_append_drop ..⟩
    have subset : tail ⊆ f := fun r hr => found.included (List.mem_of_mem_drop hr)
    have distinct : tail.Nodup := found.distinct.drop
    have sparse := expand tail subset distinct (by omega) (by omega)
    have charged := found.prefixBound tail earlier
    omega
  obtain ⟨c,before,b,eq,_,_⟩ := found.last
  have nonempty : 0 < t.length := by simp [eq]
  have sparse := expand t found.included found.distinct nonempty small.le
  have bound := found.terminal
  omega

theorem small_rank_refutation {f : CNF Nat} {h : Equations} {k : Nat}
    (shape : f.IsExactThreeDistinct) (nz : Nonzero f) (initial : XORSAT.Satisfiable h)
    (refuted : impossible (query f) h = true) (cap : rank [] h ≤ k) (positive : 0 < k)
    (expand : ExpansionThrough f k) :
    ∃ t : CNF Nat,RefutationTrace f h t ∧ t.length + 2 ≤ k := by
  obtain ⟨t,found⟩ := rank_refutation_trace shape nz initial refuted
  exact ⟨t,found,refutation_length_bound positive cap expand found⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
