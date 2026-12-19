import ResidualFourCubeSeparator

namespace CanonicalResidual.FourCube.Separator

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open ConsequenceClosure (shortWords mem_shortWords)
open Unate (Phases)
open Guarded (Query alphabet)

theorem choose_exists {p : Phases} {v : Nat} (live : v ∈ (Component.union p).distinctVars)
    (good : admissible (trial p v) = true) : ∃ t,choose p = some t := by
  cases h : choose p with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have used : trial p v ∈ candidates p := List.mem_map_of_mem live
    exact ((List.find?_eq_none.mp h) _ used good).elim

abbrev Input := Query × Plans
abbrev Prepared := Clause Nat × Quad × Bool × Plans

def prepare (p : Input) : Prepared := (alphabet p.1,p.1.2.2,ComponentFrames.noEmpty (ComponentFrames.frame p.1),p.2)

def checked (p : Prepared × Clause Nat) : Bool :=
  !(terms p.1.2.1).any fun t => allows p.1.2.2.1 p.1.2.2.2 (t ++ p.2.map Unate.flip)

def collect (p : Prepared) : CNF Nat :=
  (shortWords p.1 2).filter fun r => checked (p,r)

def summary (p : Input) : CNF Nat := collect (prepare p)

theorem checked_exact {q : Query} (ok : test (q,plans q) = true) (r : Clause Nat) :
    checked (prepare (q,plans q),r) = true ↔ ∀ a,Guarded.Holds q a → r.eval a = true := by
  let fitsTerm (t : Clause Nat) :=
    allows (ComponentFrames.noEmpty (ComponentFrames.frame q)) (plans q) (t ++ r.map Unate.flip)
  have check (t : Clause Nat) : fitsTerm t = true ↔
      ∃ a,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a t ∧ r.eval a = false := by
    change allows _ _ _ = true ↔ _
    rw [allows_exact ok]
    have both (a : Nat → Bool) :
        Fits a (t ++ r.map Unate.flip) ↔ Fits a t ∧ Fits a (r.map Unate.flip) := by
      simp only [Fits,List.forall_mem_append]
    simp only [both,BinaryAffine.pins_miss]
  change (!(terms q.2.2).any fitsTerm) = true ↔ _
  constructor
  · intro yes a h
    cases e : r.eval a
    · obtain ⟨t,ht,fit⟩ := h.2.2
      have bad : (terms q.2.2).any fitsTerm = true :=
        List.any_eq_true.mpr ⟨t,ht,(check t).mpr ⟨a,h.1,h.2.1,fit,e⟩⟩
      rw [bad] at yes
      contradiction
    · rfl
  · intro all
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    rintro yes
    obtain ⟨t,ht,found⟩ := List.any_eq_true.mp yes
    obtain ⟨a,b,g,fit,wrong⟩ := (check t).mp found
    exact Bool.false_ne_true (wrong.symm.trans (all a ⟨b,g,t,ht,fit⟩))

theorem summary_eq_guarded {q : Query} (ok : test (q,plans q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) :
    summary (q,plans q) = Guarded.summary cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  change (shortWords (alphabet q) 2).filter (fun r => checked (prepare (q,plans q),r)) =
    (shortWords (alphabet q) 2).filter (fun r => Guarded.accepted cap (Guarded.work q,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [checked_exact ok r,Guarded.accepted_exact thin enough (mem_shortWords.mp hr).2]

def attempt (p : Input) : Option (CNF Nat) :=
  if test p then Guarded.finish (summary p,p.1.2) else none

def synth (q : Query) : Option (CNF Nat) := attempt (q,plans q)

theorem synth_eq_guarded {q : Query} (ok : test (q,plans q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) : synth q = Guarded.synth cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact cap q).mpr ⟨thin,enough⟩
  simp [synth,attempt,Guarded.synth,ok,former,summary_eq_guarded ok enough]

theorem synth_adaptive {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Guarded.synth q.2.1.length q = some g := by
  by_cases ok : test (q,plans q) = true
  · exact (synth_eq_guarded ok le_rfl).symm.trans hit
  · simp [synth,attempt,ok] at hit

theorem synth_exact {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Context.Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a :=
  Guarded.synth_exact (synth_adaptive hit)

theorem synth_of_majority {q : Query} (ok : test (q,plans q) = true)
    (closed : MajorityClosed (Guarded.Holds q)) : ∃ g,synth q = some g := by
  cases other : synth q with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
    have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨thin,le_rfl⟩
    have no := (synth_eq_guarded ok le_rfl).symm.trans other
    obtain ⟨a,yes,miss⟩ := (Guarded.decline_witness former).mp no
    exact (miss ((Guarded.summary_exact_of_majority thin le_rfl closed a).mp yes)).elim

theorem decline_no_binary {q : Query} (ok : test (q,plans q) = true) (h : synth q = none)
    (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope q) a ↔ Guarded.Holds q a := by
  have narrow := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨narrow,le_rfl⟩
  exact Guarded.decline_no_binary former ((synth_eq_guarded ok le_rfl).symm.trans h) g thin

end CanonicalResidual.FourCube.Separator
