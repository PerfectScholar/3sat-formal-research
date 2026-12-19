import ResidualCyclicWindowAffinePortSymmetry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Repair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open AffineClauseVolume (Satisfiable pin_holds)
namespace Homogeneous
export CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels
  (directions translated)
end Homogeneous
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull

set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

def retained (f : CNF Nat) (l : Literal Nat) : CNF Nat :=
  f.filter fun r => !r.contains l

def pinAt (s : State) (l : Literal Nat) : State :=
  (AffineClauseLearning.pin l :: s.1,retained s.2 l)

def directionBoard (s : State) (l : Literal Nat) : XORSAT.System :=
  Homogeneous.directions s.1 ++ board (retained s.2 l)

def movable (s : State) (l : Literal Nat) : Bool :=
  Peel.flip (directionBoard s l) l.1

def eligible (s : State) (l : Literal Nat) : Bool :=
  (s.2.any fun r => r.contains l) && movable s l

def select (ls : Clause Nat) (s : State) : Option (Literal Nat) :=
  ls.find? (eligible s)

abbrev Work := State × Bool

def step (ls : Clause Nat) (w : Work) : Work :=
  if w.2 then w else
    (select ls w.1).elim (w.1,true) fun l => (pinAt w.1 l,false)

def close (s : State) : State :=
  let ls := s.2.flatten.dedup
  ((step ls)^[s.2.length] (s,false)).1

def decideState (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then RegionalFeedback.decideState (close s) else none

theorem retained_mem {f : CNF Nat} {l : Literal Nat} {r : Clause Nat} :
    r ∈ retained f l ↔ r ∈ f ∧ l ∉ r := by
  simp [retained]

theorem retained_width {f : CNF Nat} {l : Literal Nat} (thin : ∀ r ∈ f,r.length ≤ 2) :
    ∀ r ∈ retained f l,r.length ≤ 2 :=
  fun r hr => thin r (retained_mem.mp hr).1

theorem movable_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    movable s l = true ↔
      ∃ m : Nat → Bool,(Homogeneous.directions s.1).Holds m ∧ Symmetry (retained s.2 l) m ∧ m l.1 = true := by
  simp only [movable,Peel.flip,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,directionBoard,
    AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append]
  apply exists_congr
  intro m
  have symmetry : (∀ e ∈ board (retained s.2 l),e.Holds m) ↔ Symmetry (retained s.2 l) m :=
    board_exact (retained_width thin) m
  have bit : (⟨[l.1],true⟩ : Eqn).Holds m ↔ m l.1 = true := by
    simp [AffineEquation.Holds]
  rw [bit,symmetry]
  tauto

theorem movable_repair {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : movable s l = true) {a : Nat → Bool} (affine : s.1.Holds a) (model : s.2.eval a = true) :
    ∃ b : Nat → Bool,s.1.Holds b ∧ (retained s.2 l).eval b = true ∧ b l.1 = l.2 := by
  have kept : (retained s.2 l).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (retained_mem.mp hr).1
  by_cases good : a l.1 = l.2
  · exact ⟨a,affine,kept,good⟩
  · obtain ⟨m,hom,symm,flip⟩ := (movable_exact thin l).mp hit
    let b := translate m a
    have delta : (fun v => b v + a v) = m := by
      funext v
      unfold b translate
      cases m v <;> cases a v <;> rfl
    have lawful : s.1.Holds b := (Homogeneous.translated s.1 a b affine).mpr (by rw [delta]; exact hom)
    have bit : b l.1 = l.2 := by
      change m l.1 + a l.1 = l.2
      rw [flip]
      cases value : a l.1 <;> cases sign : l.2 <;> simp_all [Bool.add_eq_xor]
    exact ⟨b,lawful,symm a kept,bit⟩

theorem pinAt_exact {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : movable s l = true) : Satisfiable (pinAt s l) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,affine,kept⟩
    have bit : a l.1 = l.2 := (pin_holds ..).mp (affine _ List.mem_cons_self)
    have old : s.1.Holds a := fun e he => affine e (List.mem_cons_of_mem _ he)
    refine ⟨a,old,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    by_cases h : l ∈ r
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,h,bit⟩
    · exact (CNF.eval_eq_true_iff ..).mp kept r (retained_mem.mpr ⟨hr,h⟩)
  · rintro ⟨a,affine,model⟩
    obtain ⟨b,valid,kept,bit⟩ := movable_repair thin hit affine model
    refine ⟨b,fun e he => ?_,kept⟩
    rcases List.mem_cons.mp he with rfl | old
    · exact (pin_holds ..).mpr bit
    · exact valid e old

theorem select_mem {ls : Clause Nat} {s : State} {l : Literal Nat} (hit : select ls s = some l) :
    l ∈ ls ∧ (s.2.any fun r => r.contains l) = true ∧ movable s l = true := by
  have tested : eligible s l = true := List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit,Bool.and_eq_true_iff.mp tested⟩

theorem pinAt_shrinks {s : State} {l : Literal Nat}
    (seen : (s.2.any fun r => r.contains l) = true) : (pinAt s l).2.length < s.2.length := by
  obtain ⟨r,hr,seen⟩ := List.any_eq_true.mp seen
  unfold pinAt retained
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simpa using List.contains_iff_mem.mp seen⟩

theorem step_invariant {ls : Clause Nat} {w : Work} (thin : ∀ r ∈ w.1.2,r.length ≤ 2) :
    (∀ r ∈ (step ls w).1.2,r.length ≤ 2) ∧ (Satisfiable (step ls w).1 ↔ Satisfiable w.1) := by
  cases frozen : w.2
  · cases hit : select ls w.1 with
    | none => simpa only [step,frozen,Bool.false_eq_true,ite_false,hit,Option.elim_none] using
        And.intro thin (Iff.rfl (a := Satisfiable w.1))
    | some l =>
      have kept : ∀ r ∈ (pinAt w.1 l).2,r.length ≤ 2 := retained_width (l := l) thin
      simpa only [step,frozen,Bool.false_eq_true,ite_false,hit,Option.elim_some] using
        And.intro kept (pinAt_exact thin (select_mem hit).2.2)
  · simpa only [step,frozen,ite_true] using And.intro thin (Iff.rfl (a := Satisfiable w.1))

theorem close_invariant {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    (∀ r ∈ (close s).2,r.length ≤ 2) ∧ (Satisfiable (close s) ↔ Satisfiable s) := by
  have it (n : Nat) : let w := (step s.2.flatten.dedup)^[n] (s,false)
      (∀ r ∈ w.1.2,r.length ≤ 2) ∧ (Satisfiable w.1 ↔ Satisfiable s) := by
    induction n with
    | zero => exact ⟨thin,Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      have thisStep := step_invariant (ls := s.2.flatten.dedup) ih.1
      exact ⟨thisStep.1,thisStep.2.trans ih.2⟩
  exact it s.2.length

theorem decideState_exact {s : State} {b : Bool} (hit : decideState s = some b) :
    b = true ↔ Satisfiable s := by
  unfold decideState at hit
  by_cases width : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : ∀ r ∈ s.2,r.length ≤ 2 :=
      fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp width r hr)
    exact (RegionalFeedback.decideState_exact (by simpa only [width,ite_true] using hit)).trans
      (close_invariant thin).2
  · simp [width] at hit

#print axioms movable_exact
#print axioms pinAt_exact
#print axioms pinAt_shrinks
#print axioms close_invariant
#print axioms decideState_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Repair
