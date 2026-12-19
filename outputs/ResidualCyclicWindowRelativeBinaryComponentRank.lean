import ResidualCyclicWindowRelativeBinaryFrameClosureNative
import ResidualAffineObservationComponentsNative
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (hull hull_holds)
open AffineRelativeBasis (solveRank solveRank_exact solveRank_domain Presents)
open BinaryTorsoPath.Mixed (orElse_sound)
open CanonicalResidual.PinSummary.ExteriorScope
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open FrameClosure (Rows Small closedState closedState_width closedState_sat)



set_option maxHeartbeats 2400000

def enriched (s : State) (facts : Rows) : State := (s.1 ++ facts,s.2)

theorem enriched_sat {s : State} {facts : Rows} (sound : ∀ a, s.2.eval a = true → facts.Holds a) :
    Satisfiable (enriched s facts) ↔ Satisfiable s := by
  apply exists_congr
  intro a
  change (s.1 ++ facts).Holds a ∧ s.2.eval a = true ↔ _
  rw [AffineRelativeBasis.holds_append]
  exact ⟨fun ⟨⟨e,_⟩,f⟩ => ⟨e,f⟩,fun ⟨e,f⟩ => ⟨⟨e,sound a f⟩,f⟩⟩

theorem learned_iff_closed_frame {s : State} (width : Small s.2) (e : AffineEquation Nat) :
    e ∈ FrameClosure.close (FrameClosure.package s) ↔
      e ∈ AffineFrameConsequences.catalog s.2 ∧
        ∀ a, (closedState s).2.eval a = true → e.Holds a := by
  let j := FrameClosure.package s
  let known := FrameClosure.close j
  have subset : known ⊆ AffineFrameConsequences.catalog s.2 := by
    intro r hr
    change r ∈ FrameClosure.close j at hr
    rw [← FrameClosure.close_fixed j] at hr
    exact (FrameClosure.step_sublist j known).subset hr
  constructor
  · intro seen
    refine ⟨subset seen,fun a sat => ?_⟩
    have small : AffineWidthTwo.Narrow known := fun r hr => ((AffineFrameConsequences.catalog_iff _ _).mp (subset hr)).1
    have made : (AffineWidthTwo.asCNF known).eval a = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [closedState,FrameClosure.materialize,FrameClosure.frame,
        CNF.eval_append] using sat)).2
    exact (AffineWidthTwo.asCNF_exact small a).mp made e seen
  · rintro ⟨present,holds⟩
    obtain ⟨small,inFrame⟩ := (AffineFrameConsequences.catalog_iff s.2 e).mp present
    have fact : e ∈ hull (closedState s).2 := (AffineFrameConsequences.hull_iff (closedState_width width) e).mpr
      ⟨small,fun _ hv => FrameClosure.frame_names s.2 known (inFrame hv),holds⟩
    have learned : AffineWidthTwo.implies (FrameClosure.background j known,e) = true :=
      (AffineWidthTwo.implies_exact _ _).mpr fun a okay => okay e (List.mem_append_right _ fact)
    have next : e ∈ FrameClosure.step j known := List.mem_filter.mpr
      ⟨present,by simp [learned]⟩
    rwa [FrameClosure.close_fixed j] at next

theorem learned_literal_erases_bridge {s : State} (width : Small s.2) {v : Nat} {bit : Bool}
    (known : (⟨[v],bit⟩ : AffineEquation Nat) ∈ FrameClosure.close (FrameClosure.package s))
    {r : Clause Nat}
    (retained : r ∈ (AffineObservationRank.Components.tidy
      (enriched (closedState s) (hull (closedState s).2))).2) : (v,bit) ∉ r := by
  intro uses
  obtain ⟨a,active,fails⟩ := AffineObservationRank.Components.tidy_clause_fails retained
  obtain ⟨inPool,forced⟩ := (learned_iff_closed_frame width _).mp known
  obtain ⟨small,inFrame⟩ := (AffineFrameConsequences.catalog_iff s.2 _).mp inPool
  have marked := (AffineFrameConsequences.hull_iff (closedState_width width) (⟨[v],bit⟩ : AffineEquation Nat)).mpr
    ⟨small,fun n hv => FrameClosure.frame_names s.2 _ (inFrame hv),forced⟩
  have pinned := active _ (List.mem_append_right _ marked)
  have yes : a v = bit := by simpa [AffineEquation.Holds] using pinned
  have satisfied := (Clause.eval_eq_true_iff ..).mpr ⟨(v,bit),uses,by
    simpa [Literal.eval_eq_true_iff] using yes⟩
  rw [satisfied] at fails
  contradiction

def pieces (s : State) (facts : Rows) : List State := AffineObservationRank.Components.pieces (enriched s facts)

theorem pieces_sat (s : State) {facts : Rows} (sound : ∀ a, s.2.eval a = true → facts.Holds a) :
    Satisfiable s ↔ ∀ p ∈ pieces s facts,Satisfiable p :=
  (enriched_sat sound).symm.trans (AffineObservationRank.Components.pieces_sat (enriched s facts))

theorem pieces_width {s : State} {facts : Rows} (before : Small s.2)
    {p : State} (taken : p ∈ pieces s facts) : Small p.2 := by
  intro r hr
  have seen := Joint.packets_clause taken hr
  change r ∈ AffineClauseBatch.trim ((enriched s facts).1,AffineObservationRank.Components.liveBody (enriched s facts)) at seen
  rw [AffineClauseBatch.trim_eq] at seen
  obtain ⟨prior,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
  exact (List.length_filter_le _ _).trans (before prior hp)

def available (cap : Nat) (p : State) : Prop :=
  ¬ XORSAT.Satisfiable ((AffineRelativeBasis.project p).1 ++ hull p.2) ∨
    ∃ chosen, chosen.length ≤ cap ∧ Presents (hull p.2) (AffineRelativeBasis.project p).1 chosen

def solveParts (cap : Nat) (s : State) (facts : Rows) : Option Bool :=
  GuardFactor.collect ((pieces s facts).map (solveRank cap))

theorem solveParts_exact {cap : Nat} {s : State} {facts : Rows} {b : Bool}
    (sound : ∀ a, s.2.eval a = true → facts.Holds a) (out : solveParts cap s facts = some b) :
    b = true ↔ Satisfiable s := by
  let ps := pieces s facts
  let verdicts := ps.map (solveRank cap)
  change GuardFactor.collect verdicts = some b at out
  by_cases no : verdicts.any (· == some false) = true
  · have isFalse : false = b := by simpa [GuardFactor.collect,no] using out
    subst b
    obtain ⟨_,used,dead⟩ := List.any_eq_true.mp no
    obtain ⟨p,where_,rfl⟩ := List.mem_map.mp used
    exact iff_of_false Bool.false_ne_true fun sat => Bool.false_ne_true
      ((solveRank_exact (beq_iff_eq.mp dead)).mpr ((pieces_sat s sound).mp sat p where_))
  · by_cases yes : verdicts.all (· == some true) = true
    · have isTrue : true = b := by simpa [GuardFactor.collect,no,yes] using out
      subst b
      refine iff_of_true rfl ((pieces_sat s sound).mpr fun p hp => ?_)
      have answer := beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem hp))
      exact (solveRank_exact answer).mp rfl
    · simp [GuardFactor.collect,no,yes] at out

theorem solveParts_domain {cap : Nat} {s : State} {facts : Rows} (width : Small s.2) :
    (solveParts cap s facts).isSome = true ↔
      (∃ p ∈ pieces s facts,solveRank cap p = some false) ∨ ∀ p ∈ pieces s facts,available cap p := by
  let replies := (pieces s facts).map (solveRank cap)
  change (GuardFactor.collect replies).isSome = true ↔ _
  have bad : replies.any (· == some false) = true ↔ ∃ p ∈ pieces s facts,solveRank cap p = some false := by
    simp [replies,List.any_eq_true]
  have capacity (p : State) (hp : p ∈ pieces s facts) :
      (solveRank cap p).isSome = true ↔ available cap p :=
    (solveRank_domain cap p).trans (and_iff_right (pieces_width width hp))
  by_cases fail : replies.any (· == some false) = true
  · simp [GuardFactor.collect,fail,bad.mp fail]
  · have notBad : ¬ ∃ p ∈ pieces s facts,solveRank cap p = some false := fun h => fail (bad.mpr h)
    simp only [GuardFactor.collect,ite_eq_right fail,notBad,false_or]
    constructor
    · intro answered p hp
      apply (capacity p hp).mp
      have all : replies.all (· == some true) = true := by
        cases h : replies.all (· == some true) <;> simp_all
      simp [beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hp))]
    · intro fit
      have all : replies.all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro reply used
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
        obtain ⟨c,answer⟩ := Option.isSome_iff_exists.mp ((capacity p hp).mpr (fit p hp))
        cases c
        · exact (notBad ⟨p,hp,answer⟩).elim
        · simp [answer]
      simp [all]

def decideGiven (cap : Nat) (s : State) (facts : Rows) : Option Bool :=
  (AffineFrameRankOne.check (facts,s.1)).orElse (fun _ => solveParts cap s facts)

theorem decideGiven_exact {cap : Nat} {s : State} {b : Bool} (width : Small s.2)
    (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars) (out : decideGiven cap s (hull s.2) = some b) :
    b = true ↔ Satisfiable s :=
  orElse_sound (fun _ => AffineFrameRankOne.check_exact width scope)
    (fun _ => solveParts_exact (fun _ => hull_holds width)) out

def finishMixed (cap : Nat) (s : State) : Option Bool :=
  let closed := closedState s
  decideGiven cap closed (hull closed.2)

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then finishMixed cap s else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i good
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp good r hr)
    exact (decideGiven_exact (closedState_width width) (FrameClosure.closedState_scope s) out).trans
      (closedState_sat width)
  · contradiction

theorem solveMixed_retains (cap : Nat) {s : State} {b : Bool} (old : FrameClosure.solveMixed s = some b) :
    solveMixed cap s = some b := by
  dsimp only [FrameClosure.solveMixed] at old
  split at old
  · rename_i good
    change AffineFrameRankOne.check (hull (closedState s).2,(closedState s).1) = some b at old
    simp [solveMixed,good,finishMixed,decideGiven,old]
  · contradiction

theorem solveMixed_ready {cap : Nat} {s : State} (width : Small s.2)
    (localRank : ∀ p ∈ pieces (closedState s) (hull (closedState s).2),available cap p) :
    (solveMixed cap s).isSome = true := by
  have enabled : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have passes := (solveParts_domain (closedState_width width)).mpr (Or.inr localRank)
  unfold solveMixed finishMixed decideGiven
  simp only [enabled,ite_true]
  cases h : AffineFrameRankOne.check (hull (closedState s).2,(closedState s).1) <;> simp [passes]

#print axioms learned_iff_closed_frame
#print axioms learned_literal_erases_bridge
#print axioms pieces_width
#print axioms solveParts_domain
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_ready

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank
