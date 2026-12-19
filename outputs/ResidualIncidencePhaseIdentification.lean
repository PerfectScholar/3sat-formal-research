import ResidualBorrowedPairEliminationNative
import ResidualIncidenceTernaryDescentNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (sharedRows mentionsEither partition_eval shared_update eligiblePair pairs)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (mentions mentions_exact narrow narrow_exact pivots)
open SignedPropagationSubstitution (signedValue)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000

abbrev Rows := CNF Nat
abbrev Clause' := Clause Nat
abbrev Banks := (Rows × Rows) × (Rows × Rows)
abbrev Sheet := Rows × Banks

def binaryRows (f : Rows) : Rows := f.filter fun r => decide (r.length ≤ 2)

def banks (body : Rows) (x y : Nat) : Banks :=
  (((body.restrict x false).restrict y false,(body.restrict x false).restrict y true),
    ((body.restrict x true).restrict y false,(body.restrict x true).restrict y true))

def phase (p q : Bool) (b : Banks) : Rows :=
  if p then (if q then b.2.2 else b.2.1) else (if q then b.1.2 else b.1.1)

def prepare (f : Rows) (x y : Nat) : Sheet := (binaryRows (sharedRows f x y),banks (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.localRows f x y) x y)

def falsify (r : Clause') : Rows := r.map fun l => [(l.1,!l.2)]

def test (base : Rows) (r s : Clause') : Rows := base ++ falsify r ++ falsify s

/-- Check a discarded phase against the union of the two retained phases. -/
def covered (base keep₀ keep₁ : Rows) : Bool :=
  keep₀.all fun r => keep₁.all fun s => !TwoSAT.solve (test base r s)

def canIdentify (d : Sheet) (flip : Bool) : Bool :=
  let keep₀ := phase false flip d.2
  let keep₁ := phase true (!flip) d.2
  let off₀ := phase false (!flip) d.2
  let off₁ := phase true flip d.2
  covered (d.1 ++ off₀) keep₀ keep₁ && covered (d.1 ++ off₁) keep₀ keep₁

def substitution (x y : Nat) (flip : Bool) : SignedPropagationSubstitution.Substitution Nat :=
  fun z => if z = y then (x,flip) else (z,false)

def identify (f : Rows) (x y : Nat) (flip : Bool) : Rows :=
  SignedPropagationSubstitution.rewrite (substitution x y flip) f

private theorem falsify_exact (r : Clause') (a : Nat → Bool) :
    (falsify r).eval a = true ↔ r.eval a = false := by
  simp only [falsify,CNF.eval_map_eq_true_iff,Literal.eval,beq_iff_eq,Clause.eval,List.any_eq_false]
  constructor
  · intro h l hl
    have sign := h l hl
    cases e : a l.1 <;> cases s : l.2 <;> simp_all [Literal.eval]
  · intro h l hl
    have sign := h l hl
    cases e : a l.1 <;> cases s : l.2 <;> simp_all [Literal.eval]

theorem bad_row {g : Rows} {a : Nat → Bool} (no : ¬ g.eval a = true) :
    ∃ r ∈ g,r.eval a = false := by
  have denied : ¬ ∀ r ∈ g,r.eval a = true := fun h => no ((CNF.eval_eq_true_iff ..).mpr h)
  push Not at denied
  obtain ⟨r,used,bad⟩ := denied
  exact ⟨r,used,Bool.eq_false_of_not_eq_true bad⟩

private theorem test_binary {base : Rows} (width : ∀ r ∈ base,r.length ≤ 2) (r s : Clause') :
    ∀ q ∈ test base r s,q.length ≤ 2 := by
  intro q used
  rcases List.mem_append.mp used with prior | last
  · rcases List.mem_append.mp prior with early | middle
    · exact width q early
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp middle
      exact Nat.le_succ 1
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp last
    exact Nat.le_succ 1

theorem covered_exact {base keep₀ keep₁ : Rows} (binary : ∀ r ∈ base,r.length ≤ 2) :
    covered base keep₀ keep₁ = true ↔
      ∀ a, base.eval a = true → keep₀.eval a = true ∨ keep₁.eval a = true := by
  constructor
  · intro checked a model
    by_contra rejected
    obtain ⟨r,hr,ar⟩ := bad_row (fun h => rejected (.inl h))
    obtain ⟨s,hs,as⟩ := bad_row (fun h => rejected (.inr h))
    have no : TwoSAT.solve (test base r s) = false := by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (List.all_eq_true.mp checked _ hr) _ hs
    have found : (test base r s).eval a = true := by
      simp only [test,CNF.eval_append,model,(falsify_exact _ _).mpr ar,(falsify_exact _ _).mpr as,Bool.and_self]
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨test_binary binary r s,⟨a,found⟩⟩
    exact Bool.false_ne_true (no.symm.trans yes)
  · intro sound
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨_,a,sat⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
    simp only [test,CNF.eval_append,Bool.and_eq_true_iff,falsify_exact] at sat
    obtain ⟨⟨model,ar⟩,as⟩ := sat
    rcases sound a model with h | h
    · exact Bool.false_ne_true (ar.symm.trans ((CNF.eval_eq_true_iff ..).mp h _ hr))
    · exact Bool.false_ne_true (as.symm.trans ((CNF.eval_eq_true_iff ..).mp h _ hs))

theorem bank_exact (body : Rows) (x y : Nat) (p q : Bool) (a : Nat → Bool) :
    (phase p q (banks body x y)).eval a =
      body.eval (Function.update (Function.update a y q) x p) := by
  cases p <;> cases q <;> simp [phase,banks,CNF.eval_restrict]

private theorem shrink_on_touch {v : Nat} {b : Bool} {r : Clause'}
    (absent : (v,b) ∉ r) (hit : mentions v r = true) :
    (r.filter fun l => decide (l ≠ (v,!b))).length < r.length := by
  obtain ⟨s,hs⟩ := (mentions_exact ..).mp hit
  have opposite : (v,!b) ∈ r := by cases b <;> cases s <;> simp_all
  exact (List.length_filter_lt_length_iff_exists).mpr ⟨(v,!b),opposite,by simp⟩

theorem banks_binary {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (x y : Nat) (p q : Bool) :
    ∀ r ∈ phase p q (banks (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.localRows f x y) x y),r.length ≤ 2 := by
  intro r hr
  have source : r ∈ ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.localRows f x y).restrict x p).restrict y q := by
    cases p <;> cases q <;> simpa only [phase,banks,ite_true,ite_false,Bool.false_eq_true] using hr
  obtain ⟨mid,hmid,notY,rfl⟩ := CNF.mem_restrict.mp source
  obtain ⟨old,hold,notX,rfl⟩ := CNF.mem_restrict.mp hmid
  have was := (List.mem_filter.mp hold).1
  have seen := Bool.or_eq_true_iff.mp (List.mem_filter.mp hold).2
  rcases seen with touchX | touchY
  · have drop := shrink_on_touch notX touchX
    have last := List.length_filter_le (fun l => decide (l ≠ (y,!q)))
      (old.filter fun l => decide (l ≠ (x,!p)))
    have initial := width old was
    omega
  · by_cases xy : x = y
    · have drop := shrink_on_touch notX (xy.symm ▸ touchY)
      have last := List.length_filter_le (fun l => decide (l ≠ (y,!q)))
        (old.filter fun l => decide (l ≠ (x,!p)))
      have initial := width old was
      omega
    · obtain ⟨b,used⟩ := (mentions_exact ..).mp touchY
      have before : (y,b) ∈ old.filter (fun l => decide (l ≠ (x,!p))) :=
        List.mem_filter.mpr ⟨used,by simp [Ne.symm xy]⟩
      have drop := shrink_on_touch notY ((mentions_exact ..).mpr ⟨b,before⟩)
      have first := List.length_filter_le (fun l => decide (l ≠ (x,!p))) old
      have initial := width old was
      omega

private theorem binary_frame {f : Rows} {x y : Nat} {a : Nat → Bool}
    (model : (sharedRows f x y).eval a = true) :
    (binaryRows (sharedRows f x y)).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun _ h => (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp h).1

theorem binary_frame_width (f : Rows) : ∀ r ∈ binaryRows f,r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem phase_cover_exact {frame : Rows} {b : Banks} {flip : Bool}
    (binary : ∀ p q r, r ∈ frame ++ phase p q b → r.length ≤ 2) :
    canIdentify (frame,b) flip = true ↔
      ∀ a, frame.eval a = true → (∃ p q, (phase p q b).eval a = true) →
        ∃ p, (phase p (signedValue p flip) b).eval a = true := by
  have e₀ := covered_exact (binary false (!flip))
    (keep₀ := phase false flip b) (keep₁ := phase true (!flip) b)
  have e₁ := covered_exact (binary true flip)
    (keep₀ := phase false flip b) (keep₁ := phase true (!flip) b)
  unfold canIdentify
  dsimp only []
  rw [Bool.and_eq_true_iff,e₀,e₁]
  constructor
  · rintro ⟨left,right⟩ a exterior ⟨p,q,cell⟩
    have selected : (phase false flip b).eval a = true ∨ (phase true (!flip) b).eval a = true := by
      cases p
      · by_cases same : q = flip
        · exact .inl (same ▸ cell)
        · have opposite : q = !flip := by cases q <;> cases flip <;> simp_all
          exact left a (by simp [CNF.eval_append,exterior,← opposite,cell])
      · by_cases same : q = !flip
        · exact .inr (same ▸ cell)
        · have opposite : q = flip := by cases q <;> cases flip <;> simp_all
          exact right a (by simp [CNF.eval_append,exterior,← opposite,cell])
    rcases selected with h | h
    · exact ⟨false,by cases flip <;> simpa [signedValue] using h⟩
    · exact ⟨true,by cases flip <;> simpa [signedValue] using h⟩
  · intro check
    constructor
    · intro a model
      rw [CNF.eval_append] at model
      obtain ⟨ctx,phase₀⟩ := Bool.and_eq_true_iff.mp model
      obtain ⟨p,ok⟩ := check a ctx ⟨false,!flip,phase₀⟩
      cases p
      · exact .inl (by cases flip <;> simpa [signedValue] using ok)
      · exact .inr (by cases flip <;> simpa [signedValue] using ok)
    · intro a model
      rw [CNF.eval_append] at model
      obtain ⟨ctx,phase₁⟩ := Bool.and_eq_true_iff.mp model
      obtain ⟨p,ok⟩ := check a ctx ⟨true,flip,phase₁⟩
      cases p
      · exact .inl (by cases flip <;> simpa [signedValue] using ok)
      · exact .inr (by cases flip <;> simpa [signedValue] using ok)

private theorem restore_eq {x y : Nat} (apart : x ≠ y) (a : Nat → Bool) (p flip : Bool) :
    SignedPropagationSubstitution.restore (substitution x y flip) (Function.update a x p) =
      Function.update (Function.update a y (signedValue p flip)) x p := by
  funext z
  by_cases yy : z = y
  · subst z
    simp [SignedPropagationSubstitution.restore,substitution,Ne.symm apart]
  · simp only [SignedPropagationSubstitution.restore,substitution,ite_eq_right yy,signedValue]
    by_cases xx : z = x
    · subst z
      simp
    · simp [Function.update_of_ne xx,Function.update_of_ne yy]

theorem identify_projects_of_cover {f : Rows} {x y : Nat} {flip : Bool} (apart : x ≠ y)
    (cover : ∀ a, (sharedRows f x y).eval a = true →
      (∃ p q, (phase p q (prepare f x y).2).eval a = true) →
      ∃ p, (phase p (signedValue p flip) (prepare f x y).2).eval a = true)
    (a : Nat → Bool) :
    (∃ p, (identify f x y flip).eval (Function.update a x p) = true) ↔
      ∃ p q, f.eval (Function.update (Function.update a y q) x p) = true := by
  constructor
  · rintro ⟨p,model⟩
    refine ⟨p,signedValue p flip,?_⟩
    simpa only [identify,SignedPropagationSubstitution.rewrite_eval,restore_eq apart] using model
  · rintro ⟨p,q,model⟩
    obtain ⟨common,inside⟩ := (partition_eval f x y _).mp model
    rw [shared_update] at common
    obtain ⟨u,same⟩ := cover a common ⟨p,q,(bank_exact _ _ _ _ _ _).trans inside⟩
    refine ⟨u,?_⟩
    rw [identify,SignedPropagationSubstitution.rewrite_eval,restore_eq apart]
    refine (partition_eval f x y _).mpr ⟨(shared_update ..).trans common,?_⟩
    exact (bank_exact _ _ _ _ _ _).symm.trans same

theorem identify_projects {f : Rows} {x y : Nat} {flip : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (apart : x ≠ y) (ready : canIdentify (prepare f x y) flip = true)
    (a : Nat → Bool) :
    (∃ p, (identify f x y flip).eval (Function.update a x p) = true) ↔
      ∃ p q, f.eval (Function.update (Function.update a y q) x p) = true := by
  apply identify_projects_of_cover apart _ a
  intro b outside hasPhase
  have fits (u v : Bool) (r : Clause') (h : r ∈ (prepare f x y).1 ++ phase u v (prepare f x y).2) :
      r.length ≤ 2 :=
    (List.mem_append.mp h).elim (binary_frame_width _ _) (banks_binary width x y u v _)
  exact (phase_cover_exact fits).mp ready b (binary_frame outside) hasPhase

#print axioms covered_exact
#print axioms bank_exact
#print axioms banks_binary
#print axioms phase_cover_exact
#print axioms identify_projects_of_cover
#print axioms identify_projects

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification
