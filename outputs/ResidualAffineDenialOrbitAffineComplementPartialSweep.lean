import ResidualAffineDenialOrbitAffineComplementPartial
import ResidualAffineDenialOrbitAffineComplementPotential
import ResidualAffineDenialOrbitAffineComplementFeedback

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered)
open AffineRelativeBasis (holds_append)
open PeriodQuotient (Good)

set_option maxRecDepth 21500
set_option maxHeartbeats 5500000

def fromTable (ns : List Nat) (F : Equations) (t : Table) : Option Eqn :=
  (Feedback.canonical ns (necessary (Feedback.bare F,t))).find? fun e => !AffineWidthTwo.implies (F,e)

def firstNew (ns : List Nat) (s : Feedback.Board) : Option Eqn := s.2.findSome? (fromTable ns s.1)

def step (ns : List Nat) (s : Feedback.Board) : Option Feedback.Board :=
  if XORSAT.solve s.1 then
    let next := Feedback.advance ns s
    if next.2.length < s.2.length then some next
    else (firstNew ns s).map fun e => (e :: s.1,s.2)
  else none

def tick (ns : List Nat) (s : Feedback.State) : Feedback.State :=
  if s.1 then s else
    (step ns s.2).elim (true,s.2) fun next => (false,next)

def rounds (p : Feedback.Input) : Nat := p.2.length + (Feedback.names p).length + 2

def close (p : Feedback.Input) : Feedback.State := (tick (Feedback.names p))^[rounds p] (Feedback.start p)

def run (p : Feedback.Input) : Option Bool := Feedback.verdict (close p).2

def refutes (p : Feedback.Input) : Bool := run p == some false

def Stable (ns : List Nat) (s : Feedback.State) : Prop := s.1 = true ∧ step ns s.2 = none

noncomputable def level (p : Feedback.Input) (s : Feedback.Board) : Nat :=
  potential (Feedback.names p).toFinset s.1

noncomputable def fuelUse (p : Feedback.Input) (s : Feedback.Board) : Nat := s.2.length + level p s

def capacity (p : Feedback.Input) : Nat := (Feedback.origin p).1.length + Feedback.budget p.2 + (Feedback.names p).length + 1

noncomputable def Invariant (p : Feedback.Input) (s : Feedback.State) : Prop :=
  s.2.2.Sublist p.2 ∧ s.2.1.length + Feedback.budget s.2.2 + level p s.2 ≤ capacity p ∧
    ∀ e ∈ s.2.1, e.vars.Sublist (Feedback.names p)

theorem firstNew_none {ns : List Nat} {s : Feedback.Board} :
    firstNew ns s = none ↔ ∀ t ∈ s.2, ∀ e ∈ Feedback.canonical ns (necessary (Feedback.bare s.1,t)),
      AffineWidthTwo.implies (s.1,e) = true := by
  simp only [firstNew,List.findSome?_eq_none_iff,fromTable,List.find?_eq_none]
  simp

private theorem selected {ns : List Nat} {s : Feedback.Board} {e : Eqn} (hit : firstNew ns s = some e) :
    (∃ t ∈ s.2,e ∈ Feedback.canonical ns (necessary (Feedback.bare s.1,t))) ∧
      AffineWidthTwo.implies (s.1,e) = false := by
  obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some hit
  exact ⟨⟨t,ht,List.mem_of_find?_eq_some found⟩,by
    have wanted := List.find?_some found
    cases h : AffineWidthTwo.implies (s.1,e) <;> simp_all⟩

private theorem step_hit {ns : List Nat} {s next : Feedback.Board} (hit : step ns s = some next) :
    XORSAT.solve s.1 = true ∧
      ((Feedback.advance ns s).2.length < s.2.length ∧ next = Feedback.advance ns s ∨
        ∃ e, firstNew ns s = some e ∧ next = (e :: s.1,s.2)) := by
  unfold step at hit
  split at hit
  · rename_i live
    simp only [] at hit
    split at hit
    · rename_i fewer
      exact ⟨live,Or.inl ⟨fewer,(Option.some.inj hit).symm⟩⟩
    · obtain ⟨e,learned,eq⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨live,Or.inr ⟨e,learned,eq.symm⟩⟩
  · contradiction

theorem start_inv (p : Feedback.Input) : Invariant p (Feedback.start p) := by
  have old := Feedback.start_inv p
  have cap := (potential_bound (Feedback.names p).toFinset (Feedback.start p).2.1).trans
    (Nat.add_le_add_right (List.toFinset_card_le _) 1)
  refine ⟨old.1,?_,old.2.2⟩
  have prior := old.2.1
  change level p (Feedback.start p).2 ≤ (Feedback.names p).length + 1 at cap
  unfold capacity
  omega

private theorem board_scope {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s) :
    Covered (Feedback.names p).toFinset s.2.1 :=
  fun e he _v hv => List.mem_toFinset.mpr ((inv.2.2 e he).subset hv)

private theorem advance_level (p : Feedback.Input) (s : Feedback.Board) :
    level p (Feedback.advance (Feedback.names p) s) ≤ level p s :=
  potential_mono (fun _ fit => ((holds_append ..).mp fit).1)

private theorem new_level {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s)
    (live : XORSAT.solve s.2.1 = true) {e : Eqn}
    (found : firstNew (Feedback.names p) s.2 = some e) :
    level p (e :: s.2.1,s.2.2) < level p s.2 := by
  obtain ⟨⟨t,ht,src⟩,fresh⟩ := selected found
  apply potential_strict (board_scope inv) _ live fresh
  intro r hr _v hv
  obtain rfl := List.mem_singleton.mp hr
  exact List.mem_toFinset.mpr ((Feedback.canonical_vars src).subset hv)

theorem step_inv {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s)
    {next : Feedback.Board} (hit : step (Feedback.names p) s.2 = some next) : Invariant p (false,next) := by
  obtain ⟨live,h⟩ := step_hit hit
  rcases h with ⟨_,rfl⟩ | ⟨e,found,rfl⟩
  · refine ⟨(Feedback.pending_sublist s.2).trans inv.1,?_,?_⟩
    · have decrease := advance_level p s.2
      have charge := Feedback.round_budget s.2
      have prior := inv.2.1
      change (s.2.1 ++ Feedback.canonical (Feedback.names p) (Feedback.learnedRows (Feedback.memo s.2))).length +
        Feedback.budget (Feedback.pending (Feedback.memo s.2)) + level p (Feedback.advance (Feedback.names p) s.2) ≤ capacity p
      simp only [List.length_append,Feedback.canonical,List.length_map]
      omega
    · intro e he
      rcases List.mem_append.mp he with old | new
      · exact inv.2.2 e old
      · exact Feedback.canonical_vars new
  · refine ⟨inv.1,?_,?_⟩
    · have lower := new_level inv live found
      have prior := inv.2.1
      change (e :: s.2.1).length + Feedback.budget s.2.2 + level p (e :: s.2.1,s.2.2) ≤ capacity p
      simp only [List.length_cons]
      omega
    · intro r used
      rcases List.mem_cons.mp used with rfl | old
      · obtain ⟨⟨t,ht,src⟩,_⟩ := selected found
        exact Feedback.canonical_vars src
      · exact inv.2.2 r old

theorem step_progress {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s)
    {next : Feedback.Board} (hit : step (Feedback.names p) s.2 = some next) : fuelUse p next < fuelUse p s.2 := by
  obtain ⟨live,h⟩ := step_hit hit
  rcases h with ⟨fewer,rfl⟩ | ⟨e,found,rfl⟩
  · exact Nat.add_lt_add_of_lt_of_le fewer (advance_level p s.2)
  · exact Nat.add_lt_add_left (new_level inv live found) _

private theorem step_exact {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s)
    (good : ∀ t ∈ p.2,Good t) {next : Feedback.Board} (hit : step (Feedback.names p) s.2 = some next)
    (a : Assignment) : Feedback.Models next a ↔ Feedback.Models s.2 a := by
  rcases (step_hit hit).2 with ⟨_,rfl⟩ | ⟨e,found,rfl⟩
  · exact Feedback.advance_exact (XORSAT.nodup_labels _) (fun t ht => good t (inv.1.subset ht))
      (fun _ ht => Feedback.names_chart (inv.1.subset ht)) a
  · have preserve (fit : Feedback.Models s.2 a) : e.Holds a := by
      obtain ⟨⟨t,ht,inRows⟩,_⟩ := selected found
      have uses := inv.1.subset ht
      have base : (CollectiveCover.conditioned (Feedback.bare s.2.1)).Holds a := by
        simpa [Feedback.bare,CollectiveCover.conditioned,TwoKernels.leftRegion,TwoKernels.pinned] using fit.1
      have restrictions := necessary_sound (p := Feedback.bare s.2.1) rfl (good t uses) base (fit.2 t ht)
      have normalized := (Feedback.canonical_exact (XORSAT.nodup_labels _)
        (necessary_scope (Feedback.bare s.2.1) (Feedback.names_chart uses)) a).mpr restrictions
      exact normalized e inRows
    constructor
    · rintro ⟨base,clear⟩
      exact ⟨fun r hr => base r (List.mem_cons_of_mem _ hr),clear⟩
    · intro fit
      refine ⟨?_,fit.2⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | used
      · exact preserve fit
      · exact fit.1 r used

theorem tick_inv {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s) : Invariant p (tick (Feedback.names p) s) := by
  unfold tick
  split
  · exact inv
  · cases hit : step (Feedback.names p) s.2 with
    | none => simpa only [hit,Option.elim_none,Invariant] using inv
    | some next => simpa only [hit,Option.elim_some] using step_inv inv hit

private theorem tick_models {p : Feedback.Input} {s : Feedback.State} (inv : Invariant p s)
    (good : ∀ t ∈ p.2,Good t) (a : Assignment) :
    Feedback.Models (tick (Feedback.names p) s).2 a ↔ Feedback.Models s.2 a := by
  unfold tick
  split
  · rfl
  · cases hit : step (Feedback.names p) s.2 with
    | none => rfl
    | some next => exact step_exact inv good hit a

private theorem iterate_models (p : Feedback.Input) (good : ∀ t ∈ p.2,Good t) (a : Assignment) (n : Nat) :
    Invariant p (((tick (Feedback.names p))^[n]) (Feedback.start p)) ∧
      (Feedback.Models (((tick (Feedback.names p))^[n]) (Feedback.start p)).2 a ↔ Feedback.Models (Feedback.origin p) a) := by
  induction n with
  | zero => exact ⟨start_inv p, (Feedback.canonical_exact (XORSAT.nodup_labels _)
      (Feedback.names_board p) a).and Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨tick_inv ih.1,(tick_models ih.1 good a).trans ih.2⟩

theorem close_models (p : Feedback.Input) (good : ∀ t ∈ p.2,Good t) (a : Assignment) :
    Feedback.Models (close p).2 a ↔ Feedback.Models (Feedback.origin p) a := (iterate_models p good a _).2

private theorem stable_after (p : Feedback.Input) (n : Nat) {s : Feedback.Board} (inv : Invariant p (false,s))
    (bound : fuelUse p s < n) : Stable (Feedback.names p) (((tick (Feedback.names p))^[n]) (false,s)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases hit : step (Feedback.names p) s with
    | none =>
      have stop : tick (Feedback.names p) (false,s) = (true,s) := by simp [tick,hit]
      have frozen : tick (Feedback.names p) (true,s) = (true,s) := by simp [tick]
      rw [stop,Function.iterate_fixed frozen]
      exact ⟨rfl,hit⟩
    | some next =>
      have advance : tick (Feedback.names p) (false,s) = (false,next) := by simp [tick,hit]
      rw [advance]
      apply ih (step_inv inv hit)
      have progress := step_progress inv hit
      change fuelUse p next < fuelUse p s at progress
      omega

theorem close_stable (p : Feedback.Input) : Stable (Feedback.names p) (close p) := by
  apply stable_after p _ (start_inv p)
  have cap := (potential_bound (Feedback.names p).toFinset (Feedback.start p).2.1).trans
    (Nat.add_le_add_right (List.toFinset_card_le _) 1)
  change p.2.length + level p (Feedback.start p).2 < rounds p
  change level p (Feedback.start p).2 ≤ (Feedback.names p).length + 1 at cap
  unfold rounds
  omega

theorem run_exact {p : Feedback.Input} {b : Bool} (good : ∀ t ∈ p.2,Good t) (hit : run p = some b) :
    b = true ↔ Survives p := by
  have all : (∃ a, Feedback.Models (close p).2 a) ↔ Survives p := exists_congr (close_models p good)
  rw [← all]
  unfold run Feedback.verdict at hit
  split at hit
  · rename_i sat
    split at hit
    · rename_i empty
      obtain rfl := (Option.some.inj hit).symm
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp sat
      exact ⟨fun _ => ⟨a,fit,by simp [List.isEmpty_iff.mp empty]⟩,fun _ => rfl⟩
    · contradiction
  · rename_i unsat
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,fit,_⟩
    exact (unsat ((XORSAT.solve_eq_true_iff _).mpr ⟨a,fit⟩)).elim

theorem refutes_sound {p : Feedback.Input} (good : ∀ t ∈ p.2,Good t) (hit : refutes p = true)
    {a : Assignment} (fit : (CollectiveCover.conditioned p.1).Holds a) : ∃ t ∈ p.2,signature t.1 a ∈ t.2 := by
  classical
  by_contra no
  push Not at no
  exact Bool.false_ne_true ((run_exact good (beq_iff_eq.mp hit)).mpr ⟨a,fit,no⟩)

#print axioms firstNew_none
#print axioms step_inv
#print axioms step_progress
#print axioms close_models
#print axioms close_stable
#print axioms run_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial
