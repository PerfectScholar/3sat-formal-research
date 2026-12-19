import ResidualCyclicWindowAffineDirectedThreatClosureSolver

/-! Accumulate short consequences on the opposite branch until the fixed
catalogue has no newly refuted reading. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

abbrev Plan := State × CNF Nat
abbrev Snapshot := Bool × CNF Nat

def plan (s : State) (l : Literal Nat) : Plan := (sourceState s l,threats s l)

def frameFor (p : Plan) (old : CNF Nat) : State := (p.1.1,p.1.2 ++ old)

def step (p : Plan) (old : CNF Nat) : CNF Nat :=
  let table := Conditional.setup (frameFor p old)
  p.2.filter fun c => old.contains c || rejects table c

theorem step_spec {p : Plan} {old : CNF Nat} {c : Clause Nat} :
    c ∈ step p old ↔ c ∈ p.2 ∧ (c ∈ old ∨ rejects (Conditional.setup (frameFor p old)) c = true) := by
  simp only [step,List.mem_filter,Bool.or_eq_true_iff,List.contains_iff_mem]

theorem step_sublist (p : Plan) (old : CNF Nat) : (step p old).Sublist p.2 := List.filter_sublist

theorem step_keeps (p : Plan) {old : CNF Nat} (inside : old.Sublist p.2) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro c used
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr used))

theorem step_sound {s : State} {l : Literal Nat} {old : CNF Nat} {a : Nat → Bool}
    (board : s.1.Holds a) (base : (source s.2 l).eval a = true) (prior : old.eval a = true) :
    (step (plan s l) old).eval a = true := by
  have env := SourceEnvelope.envelope_contains board base
  let q := frameFor (plan s l) old
  have sourceFrame : (BinarySide.binaryFrame q).eval a = true := by
    refine (CNF.eval_eq_true_iff ..).mpr fun r hr => ?_
    exact (List.mem_append.mp (List.mem_filter.mp hr).1).elim
      ((CNF.eval_eq_true_iff ..).mp env r) ((CNF.eval_eq_true_iff ..).mp prior r)
  have contains : s.2 ⊆ q.2 := fun {_} hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hr))
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨inPool,known | checked⟩ := step_spec.mp used
  · exact (CNF.eval_eq_true_iff ..).mp prior c known
  · exact refuted_covered q (threats_covered_by contains inPool)
      ((rejects_agrees q c).mp checked) board sourceFrame

def rounds (p : Plan) (n : Nat) : CNF Nat := (step p)^[n] []

theorem rounds_sublist (p : Plan) (n : Nat) : (rounds p n).Sublist p.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sublist ..

theorem rounds_mono (p : Plan) {i j : Nat} (bound : i ≤ j) :
    (rounds p i).Sublist (rounds p j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le bound
  clear bound
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    have known := ih.trans (step_keeps p (rounds_sublist p (i+n)))
    simpa only [Nat.add_succ,rounds,Function.iterate_succ_apply'] using known

theorem rounds_sound {s : State} {l : Literal Nat} {a : Nat → Bool}
    (board : s.1.Holds a) (base : (source s.2 l).eval a = true) (n : Nat) :
    (rounds (plan s l) n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sound board base ih

private theorem fixed_after (p : Plan) (n : Nat) (old : CNF Nat) (inside : old.Sublist p.2)
    (room : p.2.length ≤ old.length+n) :
    step p ((step p)^[n] old) = ((step p)^[n] old) := by
  induction n generalizing old with
  | zero =>
    change step p old = old
    have keep := step_keeps p inside
    have bound := (step_sublist p old).length_le
    exact (keep.eq_of_length (by have lo := keep.length_le; omega)).symm
  | succ n ih =>
    by_cases fixed : step p old = old
    · rwa [Function.iterate_fixed fixed]
    · have keep := step_keeps p inside
      have rise := Nat.lt_of_le_of_ne keep.length_le (fun same => fixed (keep.eq_of_length same).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (step_sublist ..) (by omega)

def tick (p : Plan) (w : Snapshot) : Snapshot :=
  if w.1 then w else
    let next := step p w.2
    (next.length == w.2.length,next)

theorem tick_sublist (p : Plan) {w : Snapshot} (inside : w.2.Sublist p.2) :
    (tick p w).2.Sublist p.2 := by
  unfold tick
  split
  · exact inside
  · exact step_sublist p w.2

private theorem tick_second {p : Plan} {w : Snapshot}
    (honest : w.1 = true → step p w.2 = w.2) : (tick p w).2 = step p w.2 := by
  unfold tick
  split
  · rename_i stop
    exact (honest stop).symm
  · rfl

private theorem tick_honest {p : Plan} {w : Snapshot} (inside : w.2.Sublist p.2)
    (honest : w.1 = true → step p w.2 = w.2) :
    (tick p w).1 = true → step p (tick p w).2 = (tick p w).2 := by
  by_cases stop : w.1 = true
  · simpa only [tick,stop,ite_true] using honest
  · simp only [tick,stop,Bool.false_eq_true,ite_false,beq_iff_eq]
    intro equal
    exact congrArg (step p) ((step_keeps p inside).eq_of_length equal.symm).symm

def replay (p : Plan) (n : Nat) : Snapshot := (tick p)^[n] (false,[])

theorem replay_exact (p : Plan) (n : Nat) :
    (replay p n).2 = rounds p n ∧
      ((replay p n).1 = true → step p (replay p n).2 = (replay p n).2) := by
  induction n with
  | zero => exact ⟨rfl,by simp [replay]⟩
  | succ n ih =>
    have both : (replay p n).2.Sublist p.2 := ih.1.symm ▸ rounds_sublist p n
    unfold replay rounds
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(tick_second ih.2).trans (congrArg (step p) ih.1),tick_honest both ih.2⟩

def close (p : Plan) : CNF Nat := (replay p p.2.length).2

theorem close_fixed (p : Plan) : step p (close p) = close p := by
  rw [close,(replay_exact p _).1]
  exact fixed_after p p.2.length [] (List.nil_sublist _) (by simp)

theorem close_sublist (p : Plan) : (close p).Sublist p.2 := by
  rw [close,(replay_exact p _).1]
  exact rounds_sublist p _

theorem close_sound {s : State} {l : Literal Nat} {a : Nat → Bool}
    (board : s.1.Holds a) (base : (source s.2 l).eval a = true) :
    (close (plan s l)).eval a = true := by
  rw [close,(replay_exact ..).1]
  exact rounds_sound board base _

theorem fixed_was_checked {p : Plan} {c : Clause Nat} (inPool : c ∈ p.2) (left : c ∉ close p) :
    rejects (Conditional.setup (frameFor p (close p))) c = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact left (close_fixed p ▸ step_spec.mpr ⟨inPool,Or.inr hit⟩)

theorem first_round (s : State) (l : Literal Nat) : rounds (plan s l) 1 = learned s l := by
  simp only [rounds,Function.iterate_one,step,plan,frameFor,List.append_nil,List.contains_nil,
    Bool.false_or,learned,setup]

def frame (s : State) (l : Literal Nat) : CNF Nat :=
  let p := plan s l
  (frameFor p (close p)).2

theorem frame_width {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ frame s l,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with base | extra
  · exact SourceEnvelope.envelope_width thin l _ base
  · exact threats_width ((close_sublist _).subset extra)

theorem frame_contains {s : State} {l : Literal Nat} {a : Nat → Bool}
    (board : s.1.Holds a) (base : (source s.2 l).eval a = true) : (frame s l).eval a = true := by
  change (SourceEnvelope.envelope s l ++ close (plan s l)).eval a = true
  simp only [CNF.eval_append, SourceEnvelope.envelope_contains board base,close_sound board base,Bool.and_self]

theorem frame_source {s : State} {l : Literal Nat} {a : Nat → Bool}
    (inside : (frame s l).eval a = true) : (source s.2 l).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp inside r (List.mem_append_left _ (List.mem_append_left _ hr))

def CompleteAtFixedPoint (s : State) (l : Literal Nat) : Prop :=
  ∀ c ∈ threats s l, (¬ ∃ a,s.1.Holds a ∧ (source s.2 l).eval a = true ∧ c.eval a = false) →
    rejects (Conditional.setup (frameFor (plan s l) (close (plan s l)))) c = true

theorem fixed_lift {s : State} {l : Literal Nat} (complete : CompleteAtFixedPoint s l)
    {c : Clause Nat} (used : c ∈ threats s l) {a : Nat → Bool}
    (inside : (frame s l).eval a = true) (off : c.eval a = false) :
    ∃ b,s.1.Holds b ∧ (source s.2 l).eval b = true ∧ c.eval b = false := by
  by_contra none
  have unlearned : c ∉ close (plan s l) := fun h => Bool.false_ne_true
    (off.symm.trans ((CNF.eval_eq_true_iff ..).mp inside c (List.mem_append_right _ h)))
  exact Bool.false_ne_true
    ((fixed_was_checked (p := plan s l) used unlearned).symm.trans (complete c used none))

def compile (s : State) (l : Literal Nat) : State := compileAgainst s l (frame s l)

theorem compile_exact {s : State} {l : Literal Nat} (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (compile s l) ↔ OnFrame s l (frame s l) :=
  compile_against_exact width (frame_width width l) (fun _ => frame_source)

theorem on_joint {s : State} {l : Literal Nat} :
    OnFrame s l (frame s l) → SourceEnvelope.OnJoint s l := by
  rintro ⟨d,flip,hom,law⟩
  exact ⟨d,flip,hom,fun a g f => law a (frame_contains g f)⟩

theorem joint_exact_of_complete {s : State} {l : Literal Nat} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (complete : CompleteAtFixedPoint s l) :
    Satisfiable (compile s l) ↔ SourceEnvelope.OnJoint s l :=
  compile_exact width |>.trans ⟨on_joint,of_local_lifts width (fun _ => frame_source)
    (fun _ used _ => fixed_lift complete used)⟩

def mask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then ShortRepair.decideState (compile s l) else none

theorem mask_exact {s : State} {l : Literal Nat} {b : Bool} (hit : mask s l = some b) :
    b = true ↔ OnFrame s l (frame s l) := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · have width : ∀ r ∈ s.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)
    have decided : ShortRepair.decideState (compile s l) = some b := by simpa [mask,thin] using hit
    exact (ShortRepair.decideState_exact decided).trans (compile_exact width)
  · simp [mask,thin] at hit

theorem mask_certifies {s : State} {l : Literal Nat} (hit : mask s l = some true) :
    SourceEnvelope.OnJoint s l := on_joint ((mask_exact hit).mp rfl)

#print axioms close_fixed
#print axioms close_sound
#print axioms first_round
#print axioms fixed_was_checked
#print axioms joint_exact_of_complete
#print axioms mask_certifies

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed
