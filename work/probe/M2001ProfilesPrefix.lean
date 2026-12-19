import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 500000

abbrev Choice := Bool × Bool
abbrev Probe := Plan × Move

def choices : List Choice := [(false,false),(false,true),(true,false),(true,true)]

def allowed (p : Cached.Position) (q : Plan) (c : Choice) : Bool :=
  Synthesis.localOK p ((q,0),c.1) c.2

def action (q : Plan) (c : Choice) : Move :=
  Synthesis.moveAt ((q,0),c.1) c.2

def localChoices (p : Cached.Position) (q : Plan) : List Choice :=
  choices.filter (allowed p q)

def rehost (q : Plan) (row : Clause Nat) : Plan :=
  (q.1,((row.getD 0 (0,false),q.2.1.2),(row.getD 1 (0,false),q.2.2.2)))

def menu (p : Cached.Position) (q : Plan) : List Plan :=
  q :: p.2.2.map (rehost q)

def probes (p : Cached.Position) (catalog : List Plan) : List Probe :=
  catalog.flatMap fun q => (localChoices p q).map fun c => (q,action q c)

def keepsProbe (o : PinOracle) (old new : Plan) (c : Choice) (z : Probe) : Bool :=
  target old == target z.1 ||
    ((!Reachable.checksPair o old z.1 (action old c) z.2 ||
        Reachable.checksPair o new z.1 (action new c) z.2) &&
     (!Reachable.checksPair o z.1 old z.2 (action old c) ||
        Reachable.checksPair o z.1 new z.2 (action new c)))

def dominates (p : Cached.Position) (peer : List Probe) (old new : Plan) : Bool :=
  (target old == target new && dropped old == dropped new) &&
    (localChoices p old).all fun c => allowed p new c && peer.all (keepsProbe p.1 old new c)

def winner (p : Cached.Position) (peer : List Probe) (recipes : List Plan) : Option Plan :=
  recipes.find? fun new => recipes.all fun old => dominates p peer old new

def electOne (p : Cached.Position) (peer : List Probe) (q : Plan) : Plan :=
  (winner p peer (menu p q)).getD q

def elect (p : Cached.Position) (ps : List Plan) : List Plan :=
  let peer := probes p (ps.flatMap (menu p))
  ps.map (electOne p peer)

private theorem all_choices (c : Choice) : c ∈ choices := by
  rcases c with ⟨x,y⟩
  cases x <;> cases y <;> simp [choices]

theorem local_choices_exact (p : Cached.Position) (q : Plan) (c : Choice) :
    c ∈ localChoices p q ↔ allowed p q c = true := by
  rw [localChoices,List.mem_filter]
  exact and_iff_right (all_choices c)

theorem probe_of_allowed {p : Cached.Position} {catalog : List Plan} {q : Plan}
    (used : q ∈ catalog) {c : Choice} (a : allowed p q c = true) :
    (q,action q c) ∈ probes p catalog :=
  List.mem_flatMap.mpr ⟨q,used,List.mem_map_of_mem ((local_choices_exact ..).mpr a)⟩

theorem dominates_same {p : Cached.Position} {peer : List Probe} {old new : Plan}
    (yes : dominates p peer old new = true) :
    target old = target new ∧ dropped old = dropped new := by
  have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  exact ⟨beq_iff_eq.mp both.1,beq_iff_eq.mp both.2⟩

theorem dominates_locally {p : Cached.Position} {peer : List Probe} {old new : Plan}
    (yes : dominates p peer old new = true) {c : Choice} (a : allowed p old c = true) :
    allowed p new c = true := by
  have row := (Bool.and_eq_true_iff.mp yes).2
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp row c ((local_choices_exact ..).mpr a))).1

theorem dominates_interactions {p : Cached.Position} {peer : List Probe} {old new : Plan}
    (yes : dominates p peer old new = true) {c : Choice} (a : allowed p old c = true)
    {z : Probe} (listed : z ∈ peer) (different : target old ≠ target z.1) :
    (Reachable.checksPair p.1 old z.1 (action old c) z.2 = true →
      Reachable.checksPair p.1 new z.1 (action new c) z.2 = true) ∧
    (Reachable.checksPair p.1 z.1 old z.2 (action old c) = true →
      Reachable.checksPair p.1 z.1 new z.2 (action new c) = true) := by
  have row := (Bool.and_eq_true_iff.mp yes).2
  have chosen := List.all_eq_true.mp row c ((local_choices_exact ..).mpr a)
  have accepted := List.all_eq_true.mp (Bool.and_eq_true_iff.mp chosen).2 z listed
  have split := (Bool.or_eq_true_iff.mp accepted).resolve_left
    (fun eq => different (beq_iff_eq.mp eq))
  have cond := Bool.and_eq_true_iff.mp split
  constructor
  · intro oldPass
    simpa only [oldPass,Bool.not_true,Bool.false_or] using cond.1
  · intro oldPass
    simpa only [oldPass,Bool.not_true,Bool.false_or] using cond.2

/-- Replacing both witness rows preserves a checked interaction, because the
profile already includes the moves of recipes that can replace their peers. -/
theorem replace_two {p : Cached.Position} {catalog : List Plan} {old₁ old₂ new₁ new₂ : Plan}
    (first : dominates p (probes p catalog) old₁ new₁ = true)
    (second : dominates p (probes p catalog) old₂ new₂ = true)
    (used₂ : old₂ ∈ catalog) (newUsed₁ : new₁ ∈ catalog)
    {c d : Choice} (a : allowed p old₁ c = true) (b : allowed p old₂ d = true)
    (different : target old₁ ≠ target old₂)
    (checked : Reachable.checksPair p.1 old₁ old₂ (action old₁ c) (action old₂ d) = true) :
    Reachable.checksPair p.1 new₁ new₂ (action new₁ c) (action new₂ d) = true := by
  have phase := (dominates_interactions first a (probe_of_allowed used₂ b) different).1 checked
  have distinct : target old₂ ≠ target new₁ := by
    rw [← (dominates_same first).1]
    exact Ne.symm different
  exact (dominates_interactions second b
    (probe_of_allowed newUsed₁ (dominates_locally first a)) distinct).2 phase

theorem winner_covers {p : Cached.Position} {peer : List Probe} {recipes : List Plan} {q : Plan}
    (found : winner p peer recipes = some q) :
    q ∈ recipes ∧ ∀ old ∈ recipes, dominates p peer old q = true :=
  ⟨List.mem_of_find?_eq_some found,List.all_eq_true.mp (List.find?_some found)⟩

theorem menu_has_shape {p : Cached.Position} {q r : Plan} (used : r ∈ menu p q) :
    target r = target q ∧ dropped r = dropped q := by
  rcases List.mem_cons.mp used with rfl | other
  · exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp other
    exact ⟨rfl,rfl⟩

theorem menu_witness {p : Cached.Position} {q r : Plan} (used : r ∈ menu p q)
    (original : witness q ∈ p.2.2) (short : ∀ w ∈ p.2.2,w.length = 2) :
    witness r ∈ p.2.2 := by
  rcases List.mem_cons.mp used with rfl | other
  · exact original
  · obtain ⟨w,inBank,rfl⟩ := List.mem_map.mp other
    have len := short w inBank
    rcases w with _ | ⟨a,_ | ⟨b,tail⟩⟩
    · simp at len
    · simp at len
    · have nil : tail = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst tail
      exact inBank

private theorem dominates_self (p : Cached.Position) (peer : List Probe) (q : Plan) :
    dominates p peer q q = true := by
  unfold dominates
  simp only [beq_self_eq_true,Bool.true_and,Bool.and_self]
  apply List.all_eq_true.mpr
  intro c used
  rw [(local_choices_exact ..).mp used,Bool.true_and]
  apply List.all_eq_true.mpr
  intro z _
  unfold keepsProbe
  cases Reachable.checksPair p.1 q z.1 (action q c) z.2 <;>
    cases Reachable.checksPair p.1 z.1 q z.2 (action q c) <;> simp

theorem elect_one_member (p : Cached.Position) (peer : List Probe) (q : Plan) :
    electOne p peer q ∈ menu p q := by
  unfold electOne
  cases found : winner p peer (menu p q) with
  | none => exact List.mem_cons_self
  | some q' => exact (winner_covers found).1

theorem elect_one_dominates (p : Cached.Position) (peer : List Probe) (q : Plan) :
    dominates p peer q (electOne p peer q) = true := by
  unfold electOne
  cases found : winner p peer (menu p q) with
  | none => exact dominates_self p peer q
  | some q' => exact (winner_covers found).2 q List.mem_cons_self

theorem elected_member {p : Cached.Position} {ps : List Plan} {r : Plan} (hit : r ∈ elect p ps) :
    ∃ q ∈ ps, r ∈ menu p q := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
  exact ⟨q,hq,elect_one_member ..⟩

theorem elected_targets (p : Cached.Position) (ps : List Plan) :
    (elect p ps).map target = ps.map target := by
  unfold elect
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  exact (menu_has_shape (elect_one_member p (probes p (ps.flatMap (menu p))) q)).1


#print axioms elected_targets
end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance
