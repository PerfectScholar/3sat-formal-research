import ResidualFourCubeComponentFrames

namespace CanonicalResidual.FourCube.ComponentFrames

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open ConsequenceClosure (shortWords)
open Unate (Phases)
open Guarded (Query alphabet)

abbrev Input := Query × List Phases

def ready (p : Input) : Bool :=
  Context.widthCheck p.1.1 &&
    (p.1.2.1.all (fun r => decide (r.length ≤ 3)) &&
      p.2.all (fun piece => PackedCover.room (localInput piece)))

def prepare (p : Input) : Prepared := (alphabet p.1,p.1.2.2,board (frame p.1,p.2))

def checked (p : Prepared × Clause Nat) : Bool :=
  !(terms p.1.2.1).any fun t => allows (p.1.2.2,t ++ p.2.map Unate.flip)

def collect (p : Prepared) : CNF Nat :=
  (shortWords p.1 2).filter fun r => checked (p,r)

def summary (p : Input) : CNF Nat := collect (prepare p)

theorem ready_local {q : Query} (ok : ready (q,parts q) = true) :
    ∀ u ∈ parts q,PackedCover.shape (localInput u) = true ∧ PackedCover.room (localInput u) = true := by
  obtain ⟨base,tails⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨wide,checks⟩ := Bool.and_eq_true_iff.mp tails
  intro u hu
  refine ⟨?_,List.all_eq_true.mp checks u hu⟩
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
  apply PackedCover.shape_of_transversal
  · intro r hr
    exact (Context.widthCheck_exact _).mp base r (TwoTerminal.mem_local.mp hr).1
  · intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp wide r (TwoTerminal.mem_local.mp hr).1)
  · intro r hr contra
    obtain ⟨_,l,hl,_⟩ := TwoTerminal.mem_local.mp hr
    exact List.not_mem_nil (contra ▸ hl)

theorem table_count {u : Phases} (budget : PackedCover.room (localInput u) = true) :
    (table u).2.length = 2^(PackedCover.transversal u.2).length := by
  change ((PackedCover.words (localInput u)).map _).length = _
  rw [List.length_map,PackedCover.words_count budget]
  rfl

theorem table_within {u : Phases} (budget : PackedCover.room (localInput u) = true) :
    (table u).2.length ≤ PackedCover.budget u.2 := by
  rw [table_count budget]
  exact of_decide_eq_true budget

theorem checked_exact {q : Query} (ok : ready (q,parts q) = true) (r : Clause Nat) :
    checked (prepare (q,parts q),r) = true ↔ ∀ a,Guarded.Holds q a → r.eval a = true := by
  let trial (t : Clause Nat) := allows (board (frame q,parts q),t ++ r.map Unate.flip)
  have test (t : Clause Nat) : trial t = true ↔
      ∃ a,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a t ∧ r.eval a = false := by
    change allows _ = true ↔ _
    rw [allows_exact q _ (ready_local ok)]
    have both (a : Nat → Bool) :
        Fits a (t ++ r.map Unate.flip) ↔ Fits a t ∧ Fits a (r.map Unate.flip) := by
      simp only [Fits,List.forall_mem_append]
    simp only [both,BinaryAffine.pins_miss]
  change (!(terms q.2.2).any trial) = true ↔ _
  constructor
  · intro yes a h
    cases e : r.eval a
    · obtain ⟨t,ht,fit⟩ := h.2.2
      have bad : (terms q.2.2).any trial = true :=
        List.any_eq_true.mpr ⟨t,ht,(test t).mpr ⟨a,h.1,h.2.1,fit,e⟩⟩
      rw [bad] at yes
      contradiction
    · rfl
  · intro all
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    rintro yes
    obtain ⟨t,ht,found⟩ := List.any_eq_true.mp yes
    obtain ⟨a,b,g,fit,wrong⟩ := (test t).mp found
    exact Bool.false_ne_true (wrong.symm.trans (all a ⟨b,g,t,ht,fit⟩))

theorem summary_eq_guarded {q : Query} (ok : ready (q,parts q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) :
    summary (q,parts q) = Guarded.summary cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  change (shortWords (alphabet q) 2).filter (fun r => checked (prepare (q,parts q),r)) =
    (shortWords (alphabet q) 2).filter (fun r => Guarded.accepted cap (Guarded.work q,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [checked_exact ok r,Guarded.accepted_exact thin enough (ConsequenceClosure.mem_shortWords.mp hr).2]

def attempt (p : Input) : Option (CNF Nat) :=
  if ready p then Guarded.finish (summary p,p.1.2) else none

def synth (q : Query) : Option (CNF Nat) := attempt (q,parts q)

theorem synth_eq_guarded {q : Query} (ok : ready (q,parts q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) : synth q = Guarded.synth cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact cap q).mpr ⟨thin,enough⟩
  simp [synth,attempt,Guarded.synth,ok,former,summary_eq_guarded ok enough]

theorem synth_adaptive {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Guarded.synth q.2.1.length q = some g := by
  by_cases ok : ready (q,parts q) = true
  · exact (synth_eq_guarded ok le_rfl).symm.trans hit
  · simp [synth,attempt,ok] at hit

theorem synth_exact {q : Query} {g : CNF Nat} (hit : synth q = some g) :
    Context.Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a :=
  Guarded.synth_exact (synth_adaptive hit)

theorem synth_of_majority {q : Query} (ok : ready (q,parts q) = true)
    (closed : MajorityClosed (Guarded.Holds q)) : ∃ g,synth q = some g := by
  cases other : synth q with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
    have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨thin,le_rfl⟩
    have no := (synth_eq_guarded ok le_rfl).symm.trans other
    obtain ⟨a,yes,miss⟩ := (Guarded.decline_witness former).mp no
    exact (miss ((Guarded.summary_exact_of_majority thin le_rfl closed a).mp yes)).elim

theorem decline_no_binary {q : Query} (ok : ready (q,parts q) = true) (h : synth q = none)
    (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope q) a ↔ Guarded.Holds q a := by
  have narrow := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨narrow,le_rfl⟩
  exact Guarded.decline_no_binary former ((synth_eq_guarded ok le_rfl).symm.trans h) g thin

end CanonicalResidual.FourCube.ComponentFrames
