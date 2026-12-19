import ResidualFourCubeRecursiveSeparator

namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open Guarded (Query alphabet)
open ConsequenceClosure (shortWords mem_shortWords)
open Unate (Phases)

def assembled (k : Nat) (q : Query) : Packet (Skeleton k) :=
  collect (discover k) (q,ComponentFrames.parts q)

def ready {A : Type} (p : Query × Packet A) : Bool :=
  Context.widthCheck p.1.1 && (p.1.2.1.all (fun r => decide (r.length ≤ 3)) && complete p.2)

theorem available_succ (k : Nat) (p : Phases) :
    (∃ a,discover (k+1) p = some a) ↔
      PackedCover.room (ComponentFrames.localInput p) = true ∨
        ∃ v ∈ (Component.union p).distinctVars,
          complete (collect (discover k) (Separator.after p v false)) = true ∧
          complete (collect (discover k) (Separator.after p v true)) = true := by
  constructor
  · rintro ⟨a,h⟩
    unfold discover at h
    split at h
    · exact Or.inl ‹_›
    · obtain ⟨cut,used,_⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v,hv,rfl,check⟩ := cut_selected used
      exact Or.inr ⟨v,hv,Bool.and_eq_true_iff.mp check⟩
  · rintro (room | ⟨v,hv,lo,hi⟩)
    · exact discovered_direct room
    · exact discovered_of_cut hv lo hi

theorem discovery_monotone (k : Nat) (p : Phases) (earlier : ∃ a,discover k p = some a) :
    ∃ a,discover (k+1) p = some a := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a,found⟩ := earlier
    unfold discover at found
    split at found
    · exact discovered_direct ‹_›
    · contradiction
  | succ k ih =>
    rcases (available_succ ..).mp earlier with room | ⟨v,hv,lo,hi⟩
    · exact discovered_direct room
    · apply discovered_of_cut hv
      · exact complete_iff.mpr fun u hu => ih u (complete_iff.mp lo u hu)
      · exact complete_iff.mpr fun u hu => ih u (complete_iff.mp hi u hu)

theorem background_exact {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true) (pins : Clause Nat) :
    checkPacket (evaluate k) (mapPacket (materialize k) (assembled k q)) pins = true ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a pins := by
  obtain ⟨b,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨g,full⟩ := Bool.and_eq_true_iff.mp check
  apply checkPacket_exact full ?_ pins
  intro p part t got choice localPins
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp part
  apply evaluate_exact got
  · intro r hr
    exact (Context.widthCheck_exact _).mp b r (TwoTerminal.mem_local.mp hr).1
  · intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp g r (TwoTerminal.mem_local.mp hr).1)
  · intro r hr eq
    obtain ⟨_,l,used,_⟩ := TwoTerminal.mem_local.mp hr
    exact List.not_mem_nil (eq ▸ used)
  · exact localPins

abbrev Prepared (k : Nat) := Clause Nat × Quad × Packet (Program k)

def checked (k : Nat) (p : Prepared k × Clause Nat) : Bool :=
  !(terms p.1.2.1).any fun t => checkPacket (evaluate k) p.1.2.2 (t ++ p.2.map Unate.flip)

def prepared (k : Nat) (p : Query × Packet (Skeleton k)) : Prepared k :=
  (alphabet p.1,p.1.2.2,mapPacket (materialize k) p.2)

def collectSummary (k : Nat) (p : Prepared k) : CNF Nat :=
  (shortWords p.1 2).filter fun r => checked k (p,r)

def summary (k : Nat) (p : Query × Packet (Skeleton k)) : CNF Nat := collectSummary k (prepared k p)

theorem checked_exact {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true) (r : Clause Nat) :
    checked k (prepared k (q,assembled k q),r) = true ↔ ∀ a,Guarded.Holds q a → r.eval a = true := by
  let tryTerm (t : Clause Nat) :=
    checkPacket (evaluate k) (mapPacket (materialize k) (assembled k q)) (t ++ r.map Unate.flip)
  have next (t : Clause Nat) : tryTerm t = true ↔
      ∃ a,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a t ∧ r.eval a = false := by
    change checkPacket _ _ _ = true ↔ _
    rw [background_exact ok]
    have both (a : Nat → Bool) : Fits a (t ++ r.map Unate.flip) ↔ Fits a t ∧ Fits a (r.map Unate.flip) := by
      simp only [Fits,List.forall_mem_append]
    simp only [both,BinaryAffine.pins_miss]
  change (!(terms q.2.2).any tryTerm) = true ↔ _
  constructor
  · intro yes a h
    cases e : r.eval a
    · obtain ⟨t,ht,fit⟩ := h.2.2
      have bad : (terms q.2.2).any tryTerm = true :=
        List.any_eq_true.mpr ⟨t,ht,(next t).mpr ⟨a,h.1,h.2.1,fit,e⟩⟩
      rw [bad] at yes
      contradiction
    · rfl
  · intro all
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    rintro yes
    obtain ⟨t,ht,found⟩ := List.any_eq_true.mp yes
    obtain ⟨a,b,g,fit,wrong⟩ := (next t).mp found
    exact Bool.false_ne_true (wrong.symm.trans (all a ⟨b,g,t,ht,fit⟩))

theorem summary_eq_guarded {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) :
    summary k (q,assembled k q) = Guarded.summary cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  change (shortWords (alphabet q) 2).filter (fun r => checked k (prepared k (q,assembled k q),r)) =
    (shortWords (alphabet q) 2).filter (fun r => Guarded.accepted cap (Guarded.work q,r))
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [checked_exact ok r,Guarded.accepted_exact thin enough (mem_shortWords.mp hr).2]

def attempt (k : Nat) (p : Query × Packet (Skeleton k)) : Option (CNF Nat) :=
  if ready p then Guarded.finish (summary k p,p.1.2) else none

def synth (k : Nat) (q : Query) : Option (CNF Nat) := attempt k (q,assembled k q)

theorem synth_eq_guarded {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true)
    {cap : Nat} (enough : q.2.1.length ≤ cap) : synth k q = Guarded.synth cap q := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact cap q).mpr ⟨thin,enough⟩
  simp [synth,attempt,Guarded.synth,ok,former,summary_eq_guarded ok enough]

theorem synth_adaptive {k : Nat} {q : Query} {g : CNF Nat} (hit : synth k q = some g) :
    Guarded.synth q.2.1.length q = some g := by
  by_cases ok : ready (q,assembled k q) = true
  · exact (synth_eq_guarded ok le_rfl).symm.trans hit
  · simp [synth,attempt,ok] at hit

theorem synth_exact {k : Nat} {q : Query} {g : CNF Nat} (hit : synth k q = some g) :
    Context.Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a :=
  Guarded.synth_exact (synth_adaptive hit)

theorem synth_of_majority {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true)
    (closed : MajorityClosed (Guarded.Holds q)) : ∃ g,synth k q = some g := by
  cases other : synth k q with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
    have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨thin,le_rfl⟩
    have no := (synth_eq_guarded ok le_rfl).symm.trans other
    obtain ⟨a,yes,miss⟩ := (Guarded.decline_witness former).mp no
    exact (miss ((Guarded.summary_exact_of_majority thin le_rfl closed a).mp yes)).elim

theorem decline_no_binary {k : Nat} {q : Query} (ok : ready (q,assembled k q) = true) (h : synth k q = none)
    (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope q) a ↔ Guarded.Holds q a := by
  have narrow := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  have former := (Guarded.ready_exact q.2.1.length q).mpr ⟨narrow,le_rfl⟩
  exact Guarded.decline_no_binary former ((synth_eq_guarded ok le_rfl).symm.trans h) g thin

end CanonicalResidual.FourCube.RecursiveSeparator
