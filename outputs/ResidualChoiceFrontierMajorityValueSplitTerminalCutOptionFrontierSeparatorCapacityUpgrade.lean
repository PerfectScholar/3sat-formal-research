import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorCapacityThreshold
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorObservationCache

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityUpgrade

open Cslib.Logic.PL Cslib.Complexity
open SharedSchedules (Plan)
open ScheduleFeedback (Observation observe observeAt)

set_option maxHeartbeats 1650000

def upgradeAt (cap' : Nat) (q : Query) (ns : List Nat) (old : Observation)
    (new : List Bool × Bool) : Observation :=
  (new.1,new.2,if new.2 then
    match old.2.2 with
    | some b => some b
    | none => Dominance.solve cap' (conditioned q ns new.1)
  else some true)

def upgrade (cap' : Nat) (q : Query) (ns : List Nat) (old : List Observation) (plan : Plan) : List Observation :=
  old.zipWith (upgradeAt cap' q ns) plan

def newCalls (old : List Observation) (plan : Plan) : Nat :=
  ((old.zip plan).filter fun p => p.2.2 && p.1.2.2.isNone).length

attribute [local irreducible] conditioned Dominance.solve PatternGuard.viable

theorem upgrade_exact {width cap cap' : Nat} {q : Query} {ns : List Nat} {strong weak : CNF Nat}
    (increase : cap ≤ cap') (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ns.length ≤ width) :
    upgrade cap' q ns (observe width cap q weak ns) (PatternGuard.schedule width strong ns) =
      observe width cap' q strong ns := by
  simp only [upgrade,observe,PatternGuard.schedule,List.map_map,List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  intro w used
  rw [casesAt_exact fit,words_exact] at used
  change upgradeAt cap' q ns (observeAt cap q ns (w,PatternGuard.viable weak ns w))
    (w,PatternGuard.viable strong ns w) = observeAt cap' q ns (w,PatternGuard.viable strong ns w)
  cases keep : PatternGuard.viable strong ns w
  · rfl
  · rw [ScheduleRefresh.viable_of_entails small oldSmall entails used keep]
    change (w,true,(match Dominance.solve cap (conditioned q ns w) with
      | some b => some b | none => Dominance.solve cap' (conditioned q ns w))) =
      (w,true,Dominance.solve cap' (conditioned q ns w))
    cases earlier : Dominance.solve cap (conditioned q ns w) with
    | none => rfl
    | some b =>
      rw [CapacityThreshold.answer_extends increase earlier]

theorem cached_answer_kept {cap' : Nat} {q : Query} {ns : List Nat} {w : List Bool} {old : Observation} {answer : Bool}
    (hit : old.2.2 = some answer) :
    (upgradeAt cap' q ns old (w,true)).2.2 = some answer := by
  simp [upgradeAt,hit]

theorem upgrade_recovers {width cap cap' : Nat} {q : Query} {ns : List Nat} {strong weak : CNF Nat}
    (increase : cap ≤ cap') (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true) (fit : ns.length ≤ width) :
    ScheduleFeedback.recover ns (upgrade cap' q ns (observe width cap q weak ns)
      (PatternGuard.schedule width strong ns)) =
      PatternGuard.run cap' q ns (PatternGuard.schedule width strong ns) := by
  rw [upgrade_exact increase small oldSmall entails fit,ScheduleFeedback.recover_eq]

section
open Turing.MultiTapeTM ComputableInPolyTime
open ObservationCache (encPlan encEntry encObservation encObserved)

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList encNat
private abbrev W := encList B
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Q := encPair SignedSharing.encForm E
private abbrev C := encPair U (encPair Q K)
private abbrev L := encPair encObservation encEntry
private abbrev R := encPair C L
private abbrev I := encPair C (encPair encObserved encPlan)
private abbrev Context := Nat × (Query × List Nat)

attribute [local irreducible] upgradeAt upgrade

theorem upgradeAt_poly : ComputableInPolyTime
    (fun p : Context × (Observation × (List Bool × Bool)) => upgradeAt p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    R encObservation := by
  let d := fst C L
  let old := (snd C L).fst'
  let tag := (snd C L).snd'
  let newer := Dominance.solve_poly.comp (d.fst'.prod (conditioned_poly.comp (d.snd'.prod tag.fst')))
  have reused := optionElimWithInput (body := fun (_ : Context × (Observation × (List Bool × Bool))) b => some b)
    old.snd'.snd' newer ((optionSome B).comp (snd R B))
  have answer := tag.snd'.ite reused (const (some true))
  exact (tag.fst'.prod (tag.snd'.prod answer)).of_enc_eq (fun p => by
    unfold upgradeAt
    cases p.2.1.2.2 <;> rfl)

theorem upgrade_poly : ComputableInPolyTime
    (fun p : Context × (List Observation × Plan) => upgrade p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    I encObserved := by
  have matrix := (zip encObservation encEntry).comp (snd C (encPair encObserved encPlan))
  have inputs := (fst I L).fst'.prod (snd I L)
  exact (mapWithInput
    (f := fun (p : Context × (List Observation × Plan)) (pair : Observation × (List Bool × Bool)) =>
      upgradeAt p.1.1 p.1.2.1 p.1.2.2 pair.1 pair.2)
    matrix (upgradeAt_poly.comp inputs)).of_enc_eq (fun p => by
      unfold upgrade
      exact congrArg encObserved (List.map_uncurry_zip_eq_zipWith
        (f := upgradeAt p.1.1 p.1.2.1 p.1.2.2) (l := p.2.1) (l' := p.2.2)).symm)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityUpgrade
