import ResidualCyclicWindowAffineDirectedCollective

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 17500
set_option maxHeartbeats 3600000

def base (s : State) (l : Literal Nat) : State := UnitExchange.base s l

def learnFrom (s : State) (bank : CNF Nat) : CNF Nat :=
  let c := prepare s
  bank.filter (search c)

def learned (s : State) (l : Literal Nat) : CNF Nat := learnFrom (base s l) (threats s l)

def frame (s : State) (l : Literal Nat) : CNF Nat :=
  let q := base s l
  q.2 ++ learnFrom q (threats s l)

private theorem original_scope {s : State} {l : Literal Nat} : s.2 ⊆ (base s l).2 := fun {_} used =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ used))

theorem frame_contains {s : State} {l : Literal Nat} {a : Nat → Bool}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (board : s.1.Holds a) (ordinary : (source s.2 l).eval a = true) :
    (frame s l).eval a = true := by
  have haveBase : (base s l).2.eval a = true := Fixed.frame_contains board ordinary
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with prev | new
  · exact (CNF.eval_eq_true_iff ..).mp haveBase r prev
  · obtain ⟨inBank,hit⟩ := List.mem_filter.mp new
    exact search_sound (s := base s l) (Fixed.frame_width thin l)
      (threats_covered_by original_scope inBank) hit board haveBase

theorem frame_width {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ frame s l,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with prev | new
  · exact Fixed.frame_width thin l r prev
  · exact threats_width (List.mem_filter.mp new).1

theorem previous_frame {s : State} {l : Literal Nat} {a : Nat → Bool} (h : (frame s l).eval a = true) :
    (Fixed.frame s l).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp h r (List.mem_append_left _ used)

theorem frame_source {s : State} {l : Literal Nat} {a : Nat → Bool} (h : (frame s l).eval a = true) :
    (source s.2 l).eval a = true := Fixed.frame_source (previous_frame h)

theorem certified_removed {s : State} {l : Literal Nat} {r : Clause Nat}
    (used : r ∈ threats s l) (hit : search (prepare (base s l)) r = true)
    {a : Nat → Bool} (h : (frame s l).eval a = true) : r.eval a = true :=
  (CNF.eval_eq_true_iff ..).mp h r
    (List.mem_append_right _ (List.mem_filter.mpr ⟨used,hit⟩))

def compile (s : State) (l : Literal Nat) : State := compileAgainst s l (frame s l)

theorem compile_exact {s : State} {l : Literal Nat} (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (compile s l) ↔ OnFrame s l (frame s l) :=
  compile_against_exact width (frame_width width l) (fun _ => frame_source)

theorem preserves_previous {s : State} {l : Literal Nat} :
    OnFrame s l (UnitExchange.frame s l) → OnFrame s l (frame s l) := by
  rintro ⟨d,flip,kernel,rule⟩
  refine ⟨d,flip,kernel,fun a body => rule a ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
  intro r used
  rcases List.mem_append.mp used with raw | extra
  · exact (CNF.eval_eq_true_iff ..).mp (previous_frame body) r raw
  · obtain ⟨inBank,hit⟩ := List.mem_filter.mp extra
    exact certified_removed inBank (preserves_units hit) body

theorem on_joint {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    OnFrame s l (frame s l) → SourceEnvelope.OnJoint s l := by
  rintro ⟨d,flip,kernel,rule⟩
  exact ⟨d,flip,kernel,fun a board body => rule a (frame_contains thin board body)⟩

def Complete (s : State) (l : Literal Nat) : Prop :=
  ∀ c ∈ threats s l, (¬ ∃ a,s.1.Holds a ∧ (source s.2 l).eval a = true ∧ c.eval a = false) →
    search (prepare (base s l)) c = true

theorem joint_exact_of_complete {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (adequate : Complete s l) : Satisfiable (compile s l) ↔ SourceEnvelope.OnJoint s l := by
  refine (compile_exact thin).trans ⟨on_joint thin,of_local_lifts thin (fun _ => frame_source) ?_⟩
  intro c inBank a model off
  by_contra impossible
  exact Bool.false_ne_true (off.symm.trans (certified_removed inBank (adequate c inBank impossible) model))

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
    SourceEnvelope.OnJoint s l := by
  have gate : s.2.all AffineBinaryAbsorption.binary = true := by
    by_contra no
    simp [mask,no] at hit
  exact on_joint (fun r hr => of_decide_eq_true (List.all_eq_true.mp gate r hr)) ((mask_exact hit).mp rfl)

#print axioms frame_contains
#print axioms preserves_previous
#print axioms joint_exact_of_complete
#print axioms mask_certifies

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective
