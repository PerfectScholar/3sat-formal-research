import ResidualAffineCoverGroupedSolve
import ResidualAffineCoverPairClosureGreatest

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineCoverGuard.Restriction (PairStable rank)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

def offer (q : Query) : Option Eqn :=
  let s := prepare q
  (candidates s).find? (kills s)

def ordinary (q : Query) : Bool :=
  (AffineCoverClosure.pick q).isSome || (AffineCoverPairClosure.pickPair q).isSome

def spared (q : Query) (e : Eqn) : Denials :=
  q.2.filter fun d => !AffineWidthTwo.implies (d ++ q.1,e)

def commit (q : Query) (e : Eqn) : Query :=
  (q.1 ++ [AffineWidthTwo.negate e],spared q e)

def step (q : Query) : Query :=
  if ordinary q then AffineCoverPairClosure.step q else (offer q).elim q (commit q)

def close (q : Query) : Query := step^[q.2.length] q

def Stopped (q : Query) : Prop :=
  AffineCoverPairClosure.Stopped q ∧ offer q = none

def Stable (ds : Denials) (base : Equations) : Prop :=
  PairStable ds base ∧ ∀ e : Eqn,ProperSide base e → ¬ RawCover (base,ds) e

theorem offer_sound {q : Query} {e : Eqn} (hit : offer q = some e) :
    ProperSide q.1 e ∧ RawCover q e := by
  have test := List.find?_some (p := kills (prepare q)) hit
  have grouped := (kills_exact (prepare_valid q) e).mp test
  exact ⟨grouped.1,(prepare_cover_exact _ _).mp grouped.2⟩

theorem offer_none (q : Query) :
    offer q = none ↔ ∀ e : Eqn,ProperSide q.1 e → ¬ RawCover q e := by
  constructor
  · intro absent e proper full
    obtain ⟨r,used,_⟩ := equations_complete proper full
    obtain ⟨candidate,present,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,yes⟩ := List.mem_filter.mp present
    exact (List.find?_eq_none.mp absent candidate listed) yes
  · intro stable
    cases hit : offer q with
    | none => rfl
    | some e =>
      obtain ⟨proper,full⟩ := offer_sound hit
      exact (stable e proper full).elim

theorem ordinary_off (q : Query) :
    ordinary q = false ↔ AffineCoverPairClosure.Stopped q := by
  cases first : AffineCoverClosure.pick q <;> cases second : AffineCoverPairClosure.pickPair q <;>
    simp [ordinary,AffineCoverPairClosure.Stopped,first,second]

theorem spared_mem {q : Query} {e : Eqn} {d : Equations} :
    d ∈ spared q e ↔ d ∈ q.2 ∧ ¬ Enclosed q.1 e d := by
  simp only [spared,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    AffineWidthTwo.implies_exact,holds_append,Enclosed]
  refine and_congr_right fun _ => not_congr ?_
  exact ⟨fun test a on hit => test a ⟨hit,on⟩,fun test a h => test a h.2 h.1⟩

private theorem commit_board {q : Query} {e : Eqn} {a : Assignment}
    (on : (commit q e).1.Holds a) : q.1.Holds a ∧ ¬ e.Holds a := by
  obtain ⟨base,added⟩ := (holds_append ..).mp on
  exact ⟨base,(AffineWidthTwo.negate_exact ..).mp (added _ (by simp))⟩

theorem commit_exact {q : Query} {e : Eqn} (cover : RawCover q e) (a : Assignment) :
    AffineCoverClosure.Holds (commit q e) a ↔ AffineCoverClosure.Holds q a := by
  classical
  constructor
  · rintro ⟨on,avoid⟩
    obtain ⟨base,out⟩ := commit_board on
    refine ⟨base,fun d used hit => ?_⟩
    by_cases subset : Enclosed q.1 e d
    · exact out (subset a base hit)
    · exact avoid d (spared_mem.mpr ⟨used,subset⟩) hit
  · rintro ⟨base,avoid⟩
    have out : ¬ e.Holds a := by
      intro would
      obtain ⟨d,used,_,_,_,hit⟩ := cover a base would
      exact avoid d used hit
    have singleton : AffineSystem.Holds [AffineWidthTwo.negate e] a := by
      simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using out
    exact ⟨(holds_append ..).mpr ⟨base,singleton⟩,fun d used => avoid d (spared_mem.mp used).1⟩

theorem step_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (step q) a ↔ AffineCoverClosure.Holds q a := by
  unfold step
  split
  · exact AffineCoverPairClosure.step_exact q a
  · cases hit : offer q with
    | none => simp
    | some e => exact commit_exact (offer_sound hit).2 a

theorem step_geometry (q : Query) : Within (step q).1 q.1 ∧ (step q).2.Sublist q.2 := by
  unfold step
  split
  · exact ⟨AffineCoverPairClosure.step_board q,AffineCoverPairClosure.step_sublist q⟩
  · cases hit : offer q with
    | none => exact ⟨fun _ on => on,List.Sublist.refl _⟩
    | some e => exact ⟨fun _ on => (commit_board (e := e) on).1,List.filter_sublist⟩

theorem step_removed {q : Query} {d : Equations} (src : d ∈ q.2) (gone : d ∉ (step q).2)
    {a : Assignment} (on : (step q).1.Holds a) : ¬ d.Holds a := by
  unfold step at gone on
  split at gone
  · rename_i old
    rw [ite_eq_left old] at on
    exact AffineCoverPairClosure.step_removed src gone on
  · rename_i new
    rw [ite_eq_right new] at on
    cases hit : offer q with
    | none =>
      rw [hit] at gone
      exact (gone src).elim
    | some e =>
      rw [hit] at gone on
      have contains : Enclosed q.1 e d := Classical.byContradiction
        (fun outside => gone (spared_mem.mpr ⟨src,outside⟩))
      obtain ⟨base,banned⟩ := commit_board on
      exact fun bad => banned (contains a base bad)

private theorem step_fixed {q : Query} (done : Stopped q) : step q = q := by
  simp [step,(ordinary_off q).mpr done.1,done.2]

theorem step_progress {q : Query} (active : ¬ Stopped q) : (step q).2.length < q.2.length := by
  cases old : ordinary q with
  | true =>
    have available : ¬ AffineCoverPairClosure.Stopped q := fun h => by
      rw [(ordinary_off q).mpr h] at old
      contradiction
    simpa [step,old] using AffineCoverPairClosure.step_progress available
  | false =>
    cases hit : offer q with
    | none => exact (active ⟨(ordinary_off q).mp old,hit⟩).elim
    | some e =>
      obtain ⟨proper,full⟩ := offer_sound hit
      obtain ⟨a,on⟩ := proper.1
      obtain ⟨eOn,base⟩ := (side_exact ..).mp on
      obtain ⟨d,used,_,_,inside,_⟩ := full a base eOn
      have thinner : (spared q e).Sublist q.2 := List.filter_sublist
      have strict : (spared q e).length < q.2.length := by
        apply lt_of_le_of_ne thinner.length_le
        intro equal
        have remains := (thinner.eq_of_length equal).symm ▸ used
        exact (spared_mem.mp remains).2 inside
      simpa [step,old,hit,commit] using strict

theorem rounds_geometry (q : Query) (n : Nat) :
    Within (step^[n] q).1 q.1 ∧ (step^[n] q).2.Sublist q.2 := by
  induction n with
  | zero => exact ⟨fun _ on => on,List.Sublist.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun a on => ih.1 a ((step_geometry _).1 a on),(step_geometry _).2.trans ih.2⟩

theorem rounds_removed (q : Query) (n : Nat) {d : Equations} (src : d ∈ q.2)
    (gone : d ∉ (step^[n] q).2) {a : Assignment} (on : (step^[n] q).1.Holds a) :
    ¬ d.Holds a := by
  induction n with
  | zero => exact (gone src).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at gone on
    by_cases pending : d ∈ (step^[n] q).2
    · exact step_removed pending gone on
    · exact ih pending ((step_geometry _).1 a on)

theorem close_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (close q) a ↔ AffineCoverClosure.Holds q a := by
  have rounds (n : Nat) :
      AffineCoverClosure.Holds (step^[n] q) a ↔ AffineCoverClosure.Holds q a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact rounds _

theorem close_stops (q : Query) : Stopped (close q) := by
  have terminal (n : Nat) (s : Query) (cap : s.2.length ≤ n) : Stopped (step^[n] s) := by
    induction n generalizing s with
    | zero =>
      change Stopped s
      by_contra active
      have := step_progress active
      omega
    | succ n ih =>
      by_cases done : Stopped s
      · rwa [Function.iterate_fixed (step_fixed done)]
      · have := step_progress done
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact terminal _ _ le_rfl

theorem stopped_exact (q : Query) :
    Stopped q ↔ (∀ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1)) ∧ Stable q.2 q.1 := by
  simp only [Stopped,offer_none,AffineCoverPairClosure.stopped_iff_pairStable,Stable,and_assoc]

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

