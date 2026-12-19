import ResidualAffineDenialOrbitLocalBinaryFeedback
import ResidualProbeNative

/-! A replay records only the ternary rows shortened and the binary
unit refutations establishing those shortenings. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1100000

structure Move where
  a : Literal Nat
  b : Literal Nat
  c : Literal Nat
  choice : Fin 3

def Move.source (m : Move) : Clause Nat := [m.a,m.b,m.c]

def Move.order (m : Move) : Literal Nat × Literal Nat × Literal Nat :=
  if m.choice = 0 then (m.a,m.b,m.c)
  else if m.choice = 1 then (m.a,m.c,m.b)
  else (m.b,m.c,m.a)

def Move.head (m : Move) : Clause Nat := [m.order.1,m.order.2.1]

def Move.requires (m : Move) : CNF Nat :=
  [[Std.Sat.Literal.negate m.order.1],[Std.Sat.Literal.negate m.order.2.1],[m.order.2.2]]

def walk (f : CNF Nat) (b : CNF Nat) : List Move → Option (CNF Nat)
  | [] => some b
  | m :: tail =>
    if f.contains m.source && Probe.scan 0 (b ++ m.requires) then walk f (m.head :: b) tail else none

def replay (f : CNF Nat) (steps : List Move) (pivot : Nat) : Bool :=
  match walk f (LocalBinary.start f).1 steps with
  | none => false
  | some b => Probe.scan 0 (b.restrict pivot false) && Probe.scan 0 (b.restrict pivot true)

private theorem needs_true (m : Move) {a : Nat → Bool}
    (low : Literal.eval a m.order.1 = false) (mid : Literal.eval a m.order.2.1 = false)
    (high : Literal.eval a m.order.2.2 = true) : m.requires.eval a = true := by
  simp [Move.requires,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,low,mid,high]

private theorem eval_order (m : Move) (a : Nat → Bool) :
    m.source.eval a = (Literal.eval a m.order.1 || Literal.eval a m.order.2.1 || Literal.eval a m.order.2.2) := by
  obtain ⟨x,y,z,i⟩ := m
  fin_cases i <;> simp [Move.source,Move.order,Clause.eval_cons,Clause.eval_nil,
    Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

private theorem none_probes {b : CNF Nat} (m : Move) (quiet : LocalBinary.tryRow b m.source = none) :
    LocalBinary.probe b m.order.1 m.order.2.1 m.order.2.2 = true := by
  obtain ⟨x,y,z,i⟩ := m
  cases one : LocalBinary.probe b x y z <;> cases two : LocalBinary.probe b x z y <;>
    cases three : LocalBinary.probe b y z x <;>
    simp [Move.source,LocalBinary.tryRow,LocalBinary.shorten,one,two,three] at quiet
  fin_cases i <;> simp [Move.order,one,two,three]

private abbrev Dominates (f b : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, (LocalBinary.saturate f).1.eval a = true → b.eval a = true

private theorem mark_sound {f b : CNF Nat} (dom : Dominates f b) {m : Move} (seen : m.source ∈ f)
    (verified : Probe.scan 0 (b ++ m.requires) = true) : Dominates f (m.head :: b) := by
  let sat := (LocalBinary.saturate f).1
  have tested (a : Nat → Bool) (fit : sat.eval a = true) : m.requires.eval a ≠ true := by
    intro denied
    exact Probe.scan_sound verified ⟨a,by simp [CNF.eval_append,dom a fit,denied]⟩
  have width : LocalBinary.Binary sat := (LocalBinary.saturate_preserves f (fun _ => false)).1
  have available := LocalBinary.saturated_accounts_wide seen (by simp [Move.source])
  have absorbed : ∀ a : Nat → Bool, sat.eval a = true → m.source.eval a = true := by
    rcases available with pending | already
    · have quiet := LocalBinary.saturate_fixed f m.source pending
      have yes := none_probes m quiet
      obtain ⟨a,fit,low,mid,high⟩ := (LocalBinary.probe_iff width ..).mp yes
      exact False.elim (tested a fit (needs_true m low mid high))
    · exact already
  intro a fit
  rw [CNF.eval_cons,Bool.and_eq_true]
  refine ⟨?_,dom a fit⟩
  cases low : Literal.eval a m.order.1 <;> cases mid : Literal.eval a m.order.2.1 <;>
    simp [Move.head,Clause.eval_cons,Clause.eval_nil,low,mid]
  have high := absorbed a fit
  rw [eval_order,low,mid] at high
  exact tested a fit (needs_true m low mid (by simpa using high))

private theorem walk_sound {f b g : CNF Nat} {steps : List Move}
    (dom : Dominates f b) (checked : walk f b steps = some g) : Dominates f g := by
  induction steps generalizing b with
  | nil =>
    have eq : b = g := Option.some.inj checked
    rwa [← eq]
  | cons m tail ih =>
    unfold walk at checked
    split at checked
    · rename_i step
      obtain ⟨seen,verified⟩ := Bool.and_eq_true_iff.mp step
      exact ih (mark_sound dom (List.contains_iff_mem.mp seen) verified) checked
    · contradiction

theorem replay_sound {f : CNF Nat} {steps : List Move} {pivot : Nat}
    (checked : replay f steps pivot = true) : rejectCore f = true := by
  unfold replay at checked
  cases answer : walk f (LocalBinary.start f).1 steps with
  | none => simp [answer] at checked
  | some b =>
    simp only [answer,Bool.and_eq_true] at checked
    have includes := walk_sound (fun a => LocalBinary.saturated_initial_binary f a) answer
    apply (core_rejects_iff f).mpr
    rintro ⟨a,fit⟩
    rcases (CNF.satisfiable_iff_restrict b pivot).mp ⟨a,includes a fit⟩ with left | right
    · exact Probe.scan_sound checked.1 left
    · exact Probe.scan_sound checked.2 right

#print axioms replay_sound

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
