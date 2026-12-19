import ResidualSharedAffineBinaryProbe
import ResidualUnitCutWidthFeedback

/-! A width bound for both global probes when the affine test uses only consequences
of the prepared binary formula. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width

open Cslib.Logic.PL Cslib.Complexity
open UnitCutWidth (Bounded Covered covered_mono covered_resolve covered_empty)
open GuardedPrivateEnvelope (assume assume_width pins_exact)
open GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

def Taut (r : Clause Nat) : Prop := ∃ v, (v,true) ∈ r ∧ (v,false) ∈ r

def Explained (f : CNF Nat) (r : Clause Nat) : Prop := Taut r ∨ Covered 5 f r

theorem weaken {f : CNF Nat} {r s : Clause Nat} {w : Nat}
    (why : Taut r ∨ Covered w f r) (sub : r ⊆ s) : Taut s ∨ Covered w f s := by
  rcases why with ⟨v,pos,neg⟩ | proof
  · exact .inl ⟨v,sub pos,sub neg⟩
  · exact .inr (covered_mono proof sub)

private theorem left_taut {c d : Clause Nat} {v : Nat} (h : Taut c) :
    Taut (c.resolvent d v) ∨ d ⊆ c.resolvent d v := by
  obtain ⟨u,pos,neg⟩ := h
  by_cases same : u = v
  · subst u
    right
    intro l hl
    by_cases removed : l = (v,false)
    · exact Clause.mem_resolvent.mpr (.inl ⟨removed.symm ▸ neg,by simp [removed]⟩)
    · exact Clause.mem_resolvent.mpr (.inr ⟨hl,removed⟩)
  · exact .inl ⟨u,Clause.mem_resolvent.mpr (.inl ⟨pos,by simpa using same⟩),
      Clause.mem_resolvent.mpr (.inl ⟨neg,by simp⟩)⟩

private theorem right_taut {c d : Clause Nat} {v : Nat} (h : Taut d) :
    Taut (c.resolvent d v) ∨ c ⊆ c.resolvent d v := by
  obtain ⟨u,pos,neg⟩ := h
  by_cases same : u = v
  · subst u
    right
    intro l hl
    by_cases removed : l = (v,true)
    · exact Clause.mem_resolvent.mpr (.inr ⟨removed.symm ▸ pos,by simp [removed]⟩)
    · exact Clause.mem_resolvent.mpr (.inl ⟨hl,removed⟩)
  · exact .inl ⟨u,Clause.mem_resolvent.mpr (.inr ⟨pos,by simp⟩),
      Clause.mem_resolvent.mpr (.inr ⟨neg,by simpa using same⟩)⟩

theorem resolve {f : CNF Nat} {c d r : Clause Nat} {v w : Nat}
    (left : Taut c ∨ Covered w f c) (right : Taut d ∨ Covered w f d)
    (width : r.width ≤ w) (sub : c.resolvent d v ⊆ r) : Taut r ∨ Covered w f r := by
  rcases left with taut | lp
  · rcases left_taut (d := d) (v := v) taut with both | useRight
    · exact weaken (.inl both) sub
    · exact weaken right (fun _ h => sub (useRight h))
  rcases right with taut | rp
  · rcases right_taut (c := c) (v := v) taut with both | useLeft
    · exact weaken (.inl both) sub
    · exact weaken (.inr lp) (fun _ h => sub (useLeft h))
  exact .inr (covered_resolve lp rp width sub)

private theorem guarded_join (c r s : Clause Nat) (v : Nat) :
    (c ++ r).resolvent (c ++ s) v ⊆ c ++ r.resolvent s v := by
  intro l hl
  rcases Clause.mem_resolvent.mp hl with ⟨hl,off⟩ | ⟨hl,off⟩
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (Clause.mem_resolvent.mpr (.inl ⟨h,off⟩))
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (Clause.mem_resolvent.mpr (.inr ⟨h,off⟩))

private theorem binary_derivation {f p : CNF Nat} {c r : Clause Nat} (room : c.length + 2 ≤ 5)
    (thin : Thin p) (why : ∀ s ∈ p, Explained f (c ++ s)) (proof : p.Derives r) :
    r.length ≤ 2 ∧ Explained f (c ++ r) := by
  induction proof with
  | mem used => exact ⟨thin _ used,why _ used⟩
  | @resolvent l r v _ _ pos neg ih₁ ih₂ =>
    have left : (l.filter (· ≠ (v,true))).length < l.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,pos,by simp⟩
    have right : (r.filter (· ≠ (v,false))).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,neg,by simp⟩
    have small : (l.resolvent r v).length ≤ 2 := by
      rw [Clause.resolvent,List.length_append]
      have := ih₁.1
      have := ih₂.1
      omega
    exact ⟨small,resolve ih₁.2 ih₂.2 ((List.toFinset_card_le _).trans (by rw [List.length_append]; omega))
      (guarded_join c l r v)⟩

private theorem refute {f p : CNF Nat} {c : Clause Nat} (room : c.length + 2 ≤ 5) (thin : Thin p)
    (why : ∀ s ∈ p, Explained f (c ++ s)) (no : ¬ p.Satisfiable) : Explained f c := by
  simpa only [List.append_nil] using (binary_derivation room thin why (CNF.derives_nil_of_not_satisfiable no)).2

private theorem taut_with_pin (c : Clause Nat) (l : Literal Nat) (used : l ∈ c) :
    Taut (c ++ [(l.1,!l.2)]) := by
  rcases l with ⟨v,b⟩
  cases b
  · exact ⟨v,List.mem_append_right _ (by simp),List.mem_append_left _ used⟩
  · exact ⟨v,List.mem_append_left _ used,List.mem_append_right _ (by simp)⟩

private theorem forced {f p : CNF Nat} {c : Clause Nat} (few : c.length ≤ 2) (thin : Thin p)
    (why : ∀ s ∈ p, Explained f (c ++ s)) (l : Literal Nat)
    (impossible : ∀ a : Nat → Bool, p.eval a = true → a l.1 ≠ l.2) :
    Explained f (c ++ [(l.1,!l.2)]) := by
  let guard : Clause Nat := c ++ [(l.1,!l.2)]
  have room : guard.length + 2 ≤ 5 := by simp [guard]; omega
  apply refute (p := [l] :: p) room
  · intro r h
    rcases List.mem_cons.mp h with rfl | old
    · simp
    · exact thin r old
  · intro r h
    rcases List.mem_cons.mp h with rfl | old
    · exact .inl (by simpa only [Bool.not_not] using taut_with_pin guard (l.1,!l.2) (by simp [guard]))
    · exact weaken (why r old) (fun k hk => (List.mem_append.mp hk).elim
        (fun seen => List.mem_append_left _ (List.mem_append_left _ seen)) (List.mem_append_right _))
  · rintro ⟨a,on⟩
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_cons] using on :
      (Clause.eval a [l] && p.eval a) = true)
    obtain ⟨k,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp one
    obtain rfl := List.mem_singleton.mp used
    exact impossible a rest truth

private theorem input {f : CNF Nat} {c r : Clause Nat} (used : r ∈ f) (size : r.length ≤ 3) :
    Explained f (c ++ r) :=
  .inr ⟨r,.input used ((List.toFinset_card_le r).trans (size.trans (by decide))),
    fun _ h => List.mem_append_right _ h⟩

private theorem drop_literal {f : CNF Nat} {c r : Clause Nat} (room : c.length + r.length ≤ 5)
    (why : Explained f (c ++ r)) (l : Literal Nat) (off : Explained f (c ++ [(l.1,!l.2)])) :
    Explained f (c ++ r.filter (· ≠ l)) := by
  have width : (c ++ r.filter (· ≠ l)).width ≤ 5 := by
    have short := List.length_filter_le (l := r) (p := fun k => decide (k ≠ l))
    exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
  rcases l with ⟨v,b⟩
  cases b
  · apply resolve (v := v) off why width
    simp [Clause.resolvent]
  · apply resolve (v := v) why off width
    simp [Clause.resolvent]

private theorem filter_explained {f : CNF Nat} {c : Clause Nat} (keep : Literal Nat → Bool)
    (r : Clause Nat) (room : c.length + r.length ≤ 5) (why : Explained f (c ++ r))
    (omitted : ∀ l ∈ r, keep l = false → Explained f (c ++ [(l.1,!l.2)])) :
    Explained f (c ++ (r.filter keep).dedup) := by
  by_cases full : ∀ l ∈ r, keep l = true
  · rw [List.filter_eq_self.mpr full]
    exact weaken why (fun _ h => (List.mem_append.mp h).elim (List.mem_append_left _)
      (fun seen => List.mem_append_right _ (List.mem_dedup.mpr seen)))
  · push Not at full
    obtain ⟨l,used,off⟩ := full
    have small : (r.filter (· ≠ l)).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,used,by simp⟩
    have shorter := filter_explained keep (r.filter (· ≠ l)) (by omega)
      (drop_literal room why l (omitted l used (Bool.eq_false_of_not_eq_true off)))
      (fun k h => omitted k (List.mem_filter.mp h).1)
    apply weaken shorter
    intro k hk
    rcases List.mem_append.mp hk with carried | local_
    · exact List.mem_append_left _ carried
    · exact List.mem_append_right _ (List.mem_dedup.mpr (List.mem_filter.mpr
        ⟨(List.mem_filter.mp (List.mem_filter.mp (List.mem_dedup.mp local_)).1).1,
         (List.mem_filter.mp (List.mem_dedup.mp local_)).2⟩))
termination_by r.length

theorem prepared_explained {f g : CNF Nat} {c : Clause Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (few : c.length ≤ 2) (thin : Thin g) (prior : ∀ r ∈ g, Explained f r) :
    ∀ r ∈ prepared f g c, Explained f (c ++ r) := by
  let seed := assume g c
  have seedWidth : Thin seed := assume_width thin c
  have seedWhy : ∀ r ∈ seed, Explained f (c ++ r) := by
    intro r used
    rcases List.mem_append.mp used with assumed | learned
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp assumed
      exact .inl (taut_with_pin c l hl)
    · exact weaken (prior _ learned) (fun _ h => List.mem_append_right _ h)
  intro r used
  rcases List.mem_append.mp used with installed | retainedRow
  · exact seedWhy r installed
  · obtain ⟨s,source,rfl⟩ := List.mem_map.mp (List.mem_filter.mp retainedRow).1
    have size := small s source
    apply filter_explained _ s (by omega) (input source size)
    intro l _ off
    apply forced few seedWidth seedWhy
    intro a model truth
    have exist := (pins_exact seedWidth [l]).mpr ⟨a,model,by simpa using truth⟩
    rw [off] at exist
    contradiction

theorem binary_reject_explained {f g : CNF Nat} {c : Clause Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (few : c.length ≤ 2) (thin : Thin g) (prior : ∀ r ∈ g, Explained f r)
    (rejected : rejects f g c = true) : Explained f c := by
  apply refute (by omega) (prepared_width thin c) (prepared_explained small few thin prior)
  intro sat
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨prepared_width thin c,sat⟩
  simp [rejects,yes] at rejected

theorem mixed_reject_explained {f g : CNF Nat} {c : Clause Nat} {sys : XORSAT.System}
    (small : ∀ r ∈ f, r.length ≤ 3) (few : c.length ≤ 2) (thin : Thin g)
    (prior : ∀ r ∈ g, Explained f r)
    (redundant : ∀ a : Nat → Bool, (prepared f g c).eval a = true → sys.Holds a)
    (rejected : AffineFeedback.test f sys g c = true) : Explained f c := by
  let p := prepared f g c
  let h := AffineFeedback.board sys p
  have width : Thin p := prepared_width thin c
  have why := prepared_explained small few thin prior
  have boardHolds (a : Nat → Bool) (on : p.eval a = true) : h.Holds a :=
    (AffineRelativeBasis.holds_append ..).mpr ⟨redundant a on,AffineFrameConsequences.hull_holds width on⟩
  have cases_ : (!XORSAT.solve h || !TwoSAT.solve (AffineFeedback.extend f p h)) = true := rejected
  rcases Bool.or_eq_true_iff.mp cases_ with affine | binary
  · apply refute (by omega) width why
    rintro ⟨a,model⟩
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,boardHolds a model⟩
    rw [yes] at affine
    contradiction
  · apply refute (by omega) (AffineFeedback.extend_width width)
    · intro r used
      rcases List.mem_append.mp used with installed | kept
      · exact why r installed
      · obtain ⟨s,source,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
        have size := small s source
        apply filter_explained _ s (by omega) (input source size)
        intro l _ off
        apply forced few width why
        intro a on truth
        have yes := (AffineFeedback.live_exact h l).mpr ⟨a,boardHolds a on,truth⟩
        rw [off] at yes
        contradiction
    · intro sat
      have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨AffineFeedback.extend_width width,sat⟩
      rw [yes] at binary
      contradiction

theorem binary_rounds_explained {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) (n : Nat) :
    ∀ r ∈ SharedBinaryProbeClosure.rounds f n, Explained f r := by
  induction n with
  | zero => intro r used; exact (List.not_mem_nil used).elim
  | succ n ih =>
    intro r used
    have listed : r ∈ step (work f) (SharedBinaryProbeClosure.rounds f n) := by
      simpa only [SharedBinaryProbeClosure.rounds,Function.iterate_succ_apply'] using used
    obtain ⟨candidate,kept⟩ := List.mem_filter.mp listed
    have few := ((BinaryCoreSummary.catalog_spec _ _).mp candidate).1
    rcases Bool.or_eq_true_iff.mp kept with old | new
    · exact ih r (List.contains_iff_mem.mp old)
    · exact binary_reject_explained small few (rounds_width f n) ih new

theorem mixed_rounds_explained {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (empty : AffineCertificate.extract f = []) (n : Nat) :
    ∀ r ∈ AffineFeedback.rounds f n, Explained f r := by
  induction n with
  | zero => intro r used; exact (List.not_mem_nil used).elim
  | succ n ih =>
    intro r used
    have listed : r ∈ AffineFeedback.step (AffineFeedback.plan f) (AffineFeedback.rounds f n) := by
      simpa only [AffineFeedback.rounds,Function.iterate_succ_apply'] using used
    obtain ⟨candidate,kept⟩ := List.mem_filter.mp listed
    have few := ((BinaryCoreSummary.catalog_spec _ _).mp candidate).1
    rcases Bool.or_eq_true_iff.mp kept with old | new
    · exact ih r (List.contains_iff_mem.mp old)
    · apply mixed_reject_explained small few (AffineFeedback.rounds_width f n) ih _ new
      intro a _
      change (AffineCertificate.extract f).Holds a
      simp [empty,AffineSystem.Holds]

private theorem width_of_dead {f p : CNF Nat} (thin : Thin p) (why : ∀ r ∈ p, Explained f r)
    (dead : TwoSAT.solve p = false) : f.RefutableInWidth 5 := by
  have no : ¬ p.Satisfiable := by
    intro yes
    have contradiction_ := (TwoSAT.solve_eq_true_iff _).mpr ⟨thin,yes⟩
    rw [dead] at contradiction_
    contradiction
  have explained := refute (c := []) (by decide) thin (by simpa using why) no
  rcases explained with ⟨_,h,_⟩ | proof
  · exact (List.not_mem_nil h).elim
  · exact covered_empty proof

theorem run_refutation_width {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (empty : AffineCertificate.extract f = []) (hit : AffineFeedback.run f = some false) :
    f.RefutableInWidth 5 := by
  cases mixed : TwoSAT.solve (AffineFeedback.close f)
  · exact width_of_dead (AffineFeedback.rounds_width f _) (mixed_rounds_explained small empty _) mixed
  have fallback : SharedBinaryProbeClosure.run f = some false := by simpa [AffineFeedback.run,mixed] using hit
  cases binary : TwoSAT.solve (SharedBinaryProbeClosure.close f)
  · exact width_of_dead (rounds_width f _) (binary_rounds_explained small _) binary
  simp only [SharedBinaryProbeClosure.run,binary,Bool.not_true,Bool.false_eq_true,ite_false] at fallback
  split at fallback <;> contradiction

theorem run_undecided_of_no_width_five {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (empty : AffineCertificate.extract f = []) (unsat : ¬ f.Satisfiable) (blocked : ¬ f.RefutableInWidth 5) :
    AffineFeedback.run f = none := by
  cases result : AffineFeedback.run f with
  | none => rfl
  | some b =>
    cases b
    · exact (blocked (run_refutation_width small empty result)).elim
    · exact (unsat ((AffineFeedback.run_exact result).mp rfl)).elim

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width
