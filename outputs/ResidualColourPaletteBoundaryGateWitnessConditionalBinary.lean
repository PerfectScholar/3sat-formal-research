import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationNative

/-! Each pinned binary slice shares an implication table across all current
options. Discarding impossible options can expose further binary rows. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1900000

abbrev Input := Background × CNF Nat
abbrev Query := Input × Lit

def shortRow (r : Clause Nat) : Bool := Decidable.decide (r.length ≤ 2)

def thinPart (rs : CNF Nat) : CNF Nat := rs.filter shortRow

def slice (p : CNF Nat × Lit × CNF Nat) : CNF Nat :=
  p.1 ++ ([p.2.1] :: thinPart p.2.2)

def projection (q : Query) (pool : Clause Nat) : CNF Nat :=
  visible (pool,q.1.2)

def overlay (q : Query) (rows : CNF Nat) : Oracle :=
  build (slice (q.1.1.1,q.2,rows))

def sweep (q : Query) (pool : Clause Nat) : Clause Nat :=
  let t := overlay q (projection q pool)
  pool.filter fun l => !precedes t l l.negate

def close (q : Query) : Clause Nat :=
  (sweep q)^[Closure.alphabetCount q.1.2]
    (Pinned.close ((q.1.1.2,q.1.2),q.2))

def finalRows (q : Query) : CNF Nat := projection q (close q)

def covered (p : Oracle × CNF Nat) : Bool :=
  p.2.all fun r => shortRow r || r.any (fun t => precedes p.1 t.negate t)

def answer (q : Query) : Option Bool :=
  let rows := finalRows q
  let t := overlay q rows
  if t.1 then some false
  else if covered (t,rows) then some true else none

def forced (q : Query) (l : Lit) : Bool :=
  precedes (overlay q (finalRows q)) l.negate l

theorem thinPart_binary (rs : CNF Nat) : Binary (thinPart rs) := by
  intro r hr
  exact of_decide_eq_true (List.mem_filter.mp hr).2

theorem thinPart_eval {rs : CNF Nat} {a : Nat → Bool} (model : rs.eval a = true) :
    (thinPart rs).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r h =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp h).1

theorem thinPart_eq {rs : CNF Nat} (thin : Binary rs) : thinPart rs = rs :=
  List.filter_eq_self.mpr fun r h => decide_eq_true (thin r h)

theorem slice_binary {b rows : CNF Nat} {x : Lit} (thin : Binary b) :
    Binary (slice (b,x,rows)) := by
  intro r hr
  rcases List.mem_append.mp hr with prev | now
  · exact thin _ prev
  · rcases List.mem_cons.mp now with rfl | member
    · simp
    · exact thinPart_binary rows _ member

theorem slice_intro {b rows : CNF Nat} {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (pin : a x.1 = x.2) (model : rows.eval a = true) :
    (slice (b,x,rows)).eval a = true := by
  simp [slice,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,base,pin,thinPart_eval model]

theorem slice_elim {b rows : CNF Nat} {a : Nat → Bool} {x : Lit}
    (model : (slice (b,x,rows)).eval a = true) :
    b.eval a = true ∧ a x.1 = x.2 ∧ (thinPart rows).eval a = true := by
  simpa [slice,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_eq_true,beq_iff_eq] using model

theorem sweep_sublist (q : Query) (pool : Clause Nat) : (sweep q pool).Sublist pool :=
  List.filter_sublist

theorem iterate_sublist (q : Query) (pool : Clause Nat) (i : Nat) :
    ((sweep q)^[i] pool).Sublist pool := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (sweep_sublist _ _).trans ih

theorem close_fixed (q : Query) : sweep q (close q) = close q := by
  have less {pool : Clause Nat} (h : sweep q pool ≠ pool) : (sweep q pool).length < pool.length := by
    have sub := sweep_sublist q pool
    by_contra! eq
    exact h (sub.eq_of_length (Nat.le_antisymm sub.length_le eq))
  have bounded (i : Nat) (pool : Clause Nat) (fuel : pool.length ≤ i) :
      sweep q ((sweep q)^[i] pool) = (sweep q)^[i] pool := by
    induction i generalizing pool with
    | zero =>
      change sweep q pool = pool
      by_contra h
      have drop := less h
      omega
    | succ i ih =>
      by_cases stable : sweep q pool = pool
      · simpa only [Function.iterate_fixed stable] using stable
      · rw [Function.iterate_succ_apply]
        exact ih (sweep q pool) (by have drop := less stable; omega)
  have sub := Pinned.iterate_sublist (q.1.1.2,q.1.2)
    (Pinned.seed ((q.1.1.2,q.1.2),q.2)) (Closure.alphabetCount q.1.2)
  exact bounded _ _ (sub.length_le.trans (List.length_filter_le ..))

theorem sweep_retains {b rs : CNF Nat} {o : Oracle} (thin : Binary b) {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (full : rs.eval a = true) (pin : a x.1 = x.2) {pool : Clause Nat}
    (kept : ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ pool) :
    ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ sweep (((b,o),rs),x) pool := by
  intro t live yes
  have model := slice_intro base pin (visible_all full kept)
  refine List.mem_filter.mpr ⟨kept t live yes,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro wrong
  have edge := (GuardImplicationTable.precedes_exact (slice_binary thin) t t.negate).mp wrong
  have no := beq_iff_eq.mp (edge a model (beq_iff_eq.mpr yes))
  exact (holds_negate a t).mp no yes

theorem close_retains {b rs : CNF Nat} (thin : Binary b) {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (full : rs.eval a = true) (pin : a x.1 = x.2) :
    ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ close (((b,build b),rs),x) := by
  let q := (((b,build b),rs),x)
  have retained (i : Nat) :
      ∀ t ∈ alphabet rs,a t.1 = t.2 →
        t ∈ (sweep q)^[i] (Pinned.close ((build b,rs),x)) := by
    induction i with
    | zero => exact Pinned.close_retains thin base full pin
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact sweep_retains thin base full pin ih
  exact retained _

theorem finalRows_exact {b rs : CNF Nat} (thin : Binary b) {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (pin : a x.1 = x.2) :
    (finalRows (((b,build b),rs),x)).eval a = true ↔ rs.eval a = true :=
  ⟨visible_reflects,fun full => visible_all full (close_retains thin base full pin)⟩

theorem conflict_exact {b rows : CNF Nat} {x : Lit} (thin : Binary b) :
    (build (slice (b,x,rows))).1 = true ↔ ¬ (slice (b,x,rows)).Satisfiable :=
  GuardImplicationTable.conflict_exact (slice_binary thin)

private theorem holds_of_forced {b rows : CNF Nat} {a : Nat → Bool} {x t : Lit}
    (thin : Binary b) (model : (slice (b,x,rows)).eval a = true)
    (found : precedes (build (slice (b,x,rows))) t.negate t = true) : a t.1 = t.2 := by
  by_contra miss
  have n := (holds_negate a t).mpr miss
  have edge := (GuardImplicationTable.precedes_exact (slice_binary thin) t.negate t).mp found
  exact miss (beq_iff_eq.mp (edge a model (beq_iff_eq.mpr n)))

theorem covered_exact {b rows : CNF Nat} {a : Nat → Bool} {x : Lit}
    (thin : Binary b) (complete : covered (build (slice (b,x,rows)),rows) = true) :
    (slice (b,x,rows)).eval a = true ↔ b.eval a = true ∧ a x.1 = x.2 ∧ rows.eval a = true := by
  constructor
  · intro model
    obtain ⟨base,pin,small⟩ := slice_elim model
    refine ⟨base,pin,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp complete r hr) with short | forcedRow
    · exact (CNF.eval_eq_true_iff ..).mp small _ (List.mem_filter.mpr ⟨hr,short⟩)
    · obtain ⟨t,member,yes⟩ := List.any_eq_true.mp forcedRow
      exact (Clause.eval_eq_true_iff ..).mpr ⟨t,member,holds_of_forced thin model yes⟩
  · rintro ⟨base,pin,all⟩
    exact slice_intro base pin all

theorem forced_sound {b rs : CNF Nat} (thin : Binary b) {x t : Lit}
    (found : forced (((b,build b),rs),x) t = true) : ImpliesUnder b rs x t := by
  intro a base full pin
  have out := (finalRows_exact thin base pin).mpr full
  exact holds_of_forced thin (slice_intro base pin out) found

theorem answer_false {b rs : CNF Nat} (thin : Binary b) {x : Lit}
    (found : answer (((b,build b),rs),x) = some false) : ImpossibleUnder b rs x := by
  let q := (((b,build b),rs),x)
  have bad : (overlay q (finalRows q)).1 = true := by
    by_contra! good
    change answer q = some false at found
    simp only [answer,good,Bool.false_eq_true,ite_false] at found
    split at found <;> simp_all
  intro a base full pin
  exact (conflict_exact thin).mp bad
    ⟨a,slice_intro base pin ((finalRows_exact thin base pin).mpr full)⟩

theorem answer_true {b rs : CNF Nat} {o : Oracle} (thin : Binary b) {x : Lit}
    (found : answer (((b,o),rs),x) = some true) :
    ∃ a : Nat → Bool,b.eval a = true ∧ rs.eval a = true ∧ a x.1 = x.2 := by
  let q := (((b,o),rs),x)
  change answer q = some true at found
  have flags : (overlay q (finalRows q)).1 = false ∧ covered (overlay q (finalRows q),finalRows q) = true := by
    simp only [answer] at found
    split at found
    · contradiction
    · rename_i h
      split at found
      · rename_i yes
        exact ⟨Bool.eq_false_iff.mpr h,yes⟩
      · contradiction
  have live : (slice (b,x,finalRows q)).Satisfiable := by
    by_contra no
    have bad := (conflict_exact thin).mpr no
    change (overlay q (finalRows q)).1 = true at bad
    rw [flags.1] at bad
    contradiction
  obtain ⟨a,model⟩ := live
  obtain ⟨base,pin,keep⟩ := (covered_exact thin flags.2).mp model
  exact ⟨a,base,visible_reflects keep,pin⟩

theorem answer_available_of_binary (q : Query) (thin : Binary (finalRows q)) :
    (answer q).isSome = true := by
  have all : covered (overlay q (finalRows q),finalRows q) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (thin r hr)))
  simp only [answer,all,ite_true]
  split <;> rfl

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary
