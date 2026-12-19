import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 900000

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
  by
    change recipes.find? (fun r => recipes.all fun old => dominates p peer old r) = some q at found
    have passed : recipes.all (fun old => dominates p peer old q) = true :=
      List.find?_some (p := fun r => recipes.all fun old => dominates p peer old r) (a := q) found
    exact ⟨List.mem_of_find?_eq_some found,List.all_eq_true.mp passed⟩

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

private def mapSlot (g : Plan → Plan) (s : Synthesis.Slot) : Synthesis.Slot :=
  ((g s.1.1,s.1.2),s.2)

private theorem slots_map (ps : List Plan) (g : Plan → Plan) :
    Synthesis.slots (ps.map g) = (Synthesis.slots ps).map (mapSlot g) := by
  unfold Synthesis.slots
  rw [← List.map_zipIdx,List.flatMap_map,List.map_flatMap]
  rfl

private theorem index_mem {ps : List Plan} {s : Synthesis.Slot}
    (used : s ∈ Synthesis.slots ps) : s.1 ∈ ps.zipIdx := by
  obtain ⟨_,hn,h⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp h with rfl | rfl <;> exact hn

private theorem different_index_targets {ps : List Plan} (unique : (ps.map target).Nodup)
    {s t : Synthesis.Slot} (hs : s ∈ Synthesis.slots ps) (ht : t ∈ Synthesis.slots ps)
    (apart : s.1.2 ≠ t.1.2) : target s.1.1 ≠ target t.1.1 := by
  intro same
  have one := List.mem_zipIdx_iff_getElem?.mp (index_mem hs)
  have two := List.mem_zipIdx_iff_getElem?.mp (index_mem ht)
  have lt : s.1.2 < (ps.map target).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp one).choose
  apply apart
  apply (List.Nodup.getElem?_inj (j := t.1.2) lt unique).mp
  simp only [List.getElem?_map,one,two,Option.map_some,same]

private theorem check_of_joint {p : Cached.Position} {ps : List Plan} {a : Nat → Bool}
    (joint : Synthesis.jointCondition p ps a) {s t : Synthesis.Slot}
    (hs : s ∈ Synthesis.slots ps) (ht : t ∈ Synthesis.slots ps) (diff : s.1.2 ≠ t.1.2) :
    Reachable.checksPair p.1 s.1.1 t.1.1
      (action s.1.1 (s.2,a (Synthesis.label s))) (action t.1.1 (t.2,a (Synthesis.label t))) = true := by
  apply (Reachable.checks_pair_exact ..).mpr
  intro yes
  apply joint s hs t ht
  have card : (s.1.2 != t.1.2) = true := bne_iff_ne.mpr diff
  simpa only [Synthesis.canMeet,card,Bool.true_and,Synthesis.moveAt,Synthesis.witnessAt,Reachable.antecedents,action] using yes

attribute [local irreducible] electOne dominates localChoices probes in
theorem election_preserves_choices {p : Cached.Position} {ps : List Plan}
    (unique : (ps.map target).Nodup) (a : Nat → Bool) (yes : (Synthesis.rules p ps).eval a = true) :
    (Synthesis.rules p (elect p ps)).eval a = true := by
  let catalog := ps.flatMap (menu p)
  let peer := probes p catalog
  let g := electOne p peer
  have partition : Synthesis.slots (elect p ps) = (Synthesis.slots ps).map (mapSlot g) :=
    slots_map ps g
  obtain ⟨single,joint⟩ := (Synthesis.rules_exact ..).mp yes
  apply (Synthesis.rules_exact ..).mpr
  constructor
  · intro s hs
    rw [partition] at hs
    obtain ⟨prior,member,rfl⟩ := List.mem_map.mp hs
    let c : Choice := (prior.2,a (Synthesis.label prior))
    change allowed p (g prior.1.1) c = true
    have source : allowed p prior.1.1 c = true := single prior member
    exact dominates_locally (elect_one_dominates p peer prior.1.1) source
  · intro s hs t ht meet
    rw [partition] at hs ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have diff : x.1.2 ≠ y.1.2 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp meet).1
    have oldY : y.1.1 ∈ catalog :=
      List.mem_flatMap.mpr ⟨y.1.1,List.fst_mem_of_mem_zipIdx (index_mem hy),List.mem_cons_self⟩
    have newX : g x.1.1 ∈ catalog :=
      List.mem_flatMap.mpr ⟨x.1.1,List.fst_mem_of_mem_zipIdx (index_mem hx),elect_one_member p peer x.1.1⟩
    let c : Choice := (x.2,a (Synthesis.label x))
    let d : Choice := (y.2,a (Synthesis.label y))
    have a₁ : allowed p x.1.1 c = true := single x hx
    have a₂ : allowed p y.1.1 d = true := single y hy
    have pairPass :
        Reachable.checksPair p.1 x.1.1 y.1.1 (action x.1.1 c) (action y.1.1 d) = true :=
      check_of_joint joint hx hy diff
    have survived : Reachable.checksPair p.1 (g x.1.1) (g y.1.1)
        (action (g x.1.1) c) (action (g y.1.1) d) = true :=
      replace_two (elect_one_dominates p peer x.1.1) (elect_one_dominates p peer y.1.1)
        oldY newX a₁ a₂ (different_index_targets unique hx hy diff) pairPass
    change pinCompatible p.1 (action (g x.1.1) c).2 (action (g y.1.1) d).2 = true
    have jointPin : Shared.check p.1.1 (Reachable.antecedents p.1.2 (g x.1.1) (g y.1.1)
      (action (g x.1.1) c) (action (g y.1.1) d)) = true := (Bool.and_eq_true_iff.mp meet).2
    exact (Reachable.checks_pair_exact ..).mp survived jointPin

#print axioms dominates_interactions
#print axioms replace_two
#print axioms winner_covers
#print axioms elected_targets
#print axioms election_preserves_choices

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance
