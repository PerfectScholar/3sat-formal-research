import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorFeedbackRounds
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceGrouped

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow

open SignedSharing (Form Source rowHolds)
open Merge (Edges Walk connected connected_exact)

set_option maxHeartbeats 1600000
attribute [local irreducible] project layer separated connected

theorem one_obligation_total {q : Query} (few : (prepare q).2.length ≤ 1) :
    ∃ b,Dominance.solve 1 q = some b := by
  let d := snapshot q
  let first := initial 1 d
  have frame : first.1.2 = d.2.2 := rfl
  let seen := (withPins d.1 (graphNames d.2.1)).dedup
  let gs := [project (boundary d.1 seen (names d.2.2)) d.2.1].filter (separated d.1)
  have fits : gs.length ≤ 1 := List.length_filter_le ..
  have ready : first.2 = some gs := by
    change (if gs.length ≤ 1 then some gs else none) = some gs
    exact ite_eq_left fits
  have small : d.2.2.length ≤ 1 := few
  have result : ∃ out, (reducedRun Dominance.minimal 1 d).2 = some out := by
    cases h : d.2.2 with
    | nil =>
      have length : d.2.2.length = 0 := by simp [h]
      exact ⟨gs,by unfold reducedRun; rw [length]; exact ready⟩
    | cons c tail =>
      have tailNil : tail = [] := by
        have len : (c :: tail).length ≤ 1 := h ▸ small
        exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst tail
      have length : d.2.2.length = 1 := by simp [h]
      let past := first.1.1
      have state : first = ((past,[c]),some gs) := by
        exact Prod.ext (Prod.ext rfl (frame.trans h)) ready
      let live := boundary d.1 (seenNext past c) (names [])
      have pinsOnly : ∀ x ∈ live,x = d.1.1 ∨ x = d.1.2 := by
        intro x used
        simpa [live,boundary,names,withPins] using used
      let fresh := layer d.1 live c gs
      have one : (Dominance.minimal fresh).length ≤ 1 :=
        (Dominance.minimal_sublist fresh).length_le.trans
          (Dominance.Checkpoint.layer_pins_only d.1 live c gs pinsOnly)
      refine ⟨Dominance.minimal fresh,?_⟩
      unfold reducedRun
      rw [length]
      change (reducedTick Dominance.minimal 1 d.1 first).2 = some (Dominance.minimal fresh)
      rw [state]
      unfold reducedTick reduceStore
      change ((tick (2*1) d.1 ((past,[c]),some gs)).2.bind
        (fun xs => limit 1 (Dominance.minimal xs))) = some (Dominance.minimal fresh)
      rw [Dominance.next_full_layer fits]
      change (if (Dominance.minimal fresh).length ≤ 1 then some (Dominance.minimal fresh) else none) = _
      exact ite_eq_left one
  obtain ⟨out,valid⟩ := result
  exact ⟨!out.isEmpty,by unfold Dominance.solve reducedSolve; rw [show snapshot q = d from rfl,valid]; rfl⟩

def pins : Ports.Ends := (0,1)

def candidates : List Nat := [2,3,4]

def costly : Form := [(0,6,7),(0,6,2),(8,6,7),(8,8,3),(8,8,4)]

def supporting (pass : Bool) : Form :=
  let p := if pass then 1 else 0
  [(9,p,p),(2,9,9),(9,9,3),(9,9,4)]

def exampleQuery (pass : Bool) : Query := (costly ++ supporting pass,pins)

private def firstChoice : Clause := ((0,6),(0,7))

private def finalChoice : Clause := ((6,8),(7,8))

private theorem empty_walk (x y : Nat) : Walk [] x y ↔ x = y :=
  (connected_exact [] x y).symm.trans (Anchors.empty_connected x y)

private theorem empty_conn (x y : Nat) : connected [] x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Anchors.empty_connected,beq_iff_eq]

private theorem single_conn (a b x y : Nat) :
    connected [(a,b)] x y =
      ((x == y) || ((x == a) && (b == y)) || ((x == b) && (a == y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [connected_exact,walk_cons,empty_walk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  tauto

private theorem project_empty (live : List Nat) : project live [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y⟩ used
  obtain ⟨_,ordered,path⟩ := project_edge.mp used
  exact (Nat.ne_of_lt ordered) ((empty_walk ..).mp path)

private theorem project_single (live : List Nat) (a b : Nat) :
    project live [(a,b)] =
      (pairs live).filter (fun (x,y) => Decidable.decide (x < y) &&
        ((x == y) || ((x == a) && (b == y)) || ((x == b) && (a == y)))) := by
  unfold project
  apply List.filter_congr
  rintro ⟨x,y⟩ _
  rw [single_conn]

private theorem high_snapshot (y z : Bool) :
    snapshot (conditioned (costly,pins) candidates [true,y,z]) = (pins,[],[firstChoice,finalChoice]) := by
  cases y <;> cases z <;> rfl

private theorem low_snapshot (y z : Bool) :
    snapshot (conditioned (costly,pins) candidates [false,y,z]) = (pins,[(0,6)],[finalChoice]) := by
  cases y <;> cases z <;> rfl

private theorem high_initial :
    initial 1 (pins,[],[firstChoice,finalChoice]) = (([0,1],[firstChoice,finalChoice]),some [[]]) := by
  simp only [initial,project_empty]
  change (([0,1],[firstChoice,finalChoice]),limit 1 ([[]].filter (separated pins))) = _
  simp [separated,pins,empty_conn,limit]

private theorem high_layer :
    layer pins (boundary pins (seenNext [0,1] firstChoice) (names [finalChoice])) firstChoice [[]] =
      [[(0,6)],[(0,7)]] := by
  have live : boundary pins (seenNext [0,1] firstChoice) (names [finalChoice]) = [0,1,6,7] := rfl
  rw [live]
  unfold layer
  change (([project [0,1,6,7] [(0,6)],project [0,1,6,7] [(0,7)]]).filter (separated pins)).dedup = _
  have left : project [0,1,6,7] [(0,6)] = [(0,6)] := by rw [project_single]; rfl
  have right : project [0,1,6,7] [(0,7)] = [(0,7)] := by rw [project_single]; rfl
  have pinLeft : separated pins [(0,6)] = true := by simp [separated,pins,single_conn]
  have pinRight : separated pins [(0,7)] = true := by simp [separated,pins,single_conn]
  rw [left,right]
  simp only [List.filter_cons,pinLeft,pinRight,List.filter_nil,ite_true]
  rfl

theorem costly_high_unknown (y z : Bool) :
    Dominance.solve 1 (conditioned (costly,pins) candidates [true,y,z]) = none := by
  unfold Dominance.solve reducedSolve
  rw [high_snapshot]
  change (reducedTick Dominance.minimal 1 pins
    (reducedTick Dominance.minimal 1 pins (initial 1 (pins,[],[firstChoice,finalChoice])))).2.map _ = none
  rw [high_initial]
  have cutoff : reducedTick Dominance.minimal 1 pins (([0,1],[firstChoice,finalChoice]),some [[]]) =
      ((seenNext [0,1] firstChoice,[finalChoice]),none) := by
    apply Prod.ext
    · rfl
    · unfold reducedTick reduceStore
      change ((tick 2 pins (([0,1],[firstChoice,finalChoice]),some [[]])).2.bind
        (fun gs => limit 1 (Dominance.minimal gs))) = none
      rw [Dominance.next_full_layer (show ([[]] : List Edges).length ≤ 1 by decide),high_layer]
      rfl
  rw [cutoff]
  rfl

private theorem costly_low_model (y z : Bool) : Pinned (conditioned (costly,pins) candidates [false,y,z]) := by
  let a : Nat → Bool := fun v => v != 1
  refine ⟨a,?_,rfl,rfl⟩
  cases y <;> cases z <;>
    (intro t seen
     change t ∈ [(0,6,7),(0,6,1),(8,6,7),(8,8,_),(8,8,_)] at seen
     simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
     rcases seen with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl)

theorem costly_low_decides (y z : Bool) :
    Dominance.solve 1 (conditioned (costly,pins) candidates [false,y,z]) = some true := by
  have small : (prepare (conditioned (costly,pins) candidates [false,y,z])).2.length ≤ 1 := by
    change (snapshot (conditioned (costly,pins) candidates [false,y,z])).2.2.length ≤ 1
    rw [low_snapshot]
    exact Nat.le_refl _
  obtain ⟨b,result⟩ := one_obligation_total small
  have yes := (Dominance.solve_sound result).mpr (costly_low_model y z)
  simpa [yes] using result

private theorem teaching_conditioned (pass x y z : Bool) :
    conditioned (supporting pass,pins) candidates [x,y,z] =
      ([(9,if pass then 1 else 0,if pass then 1 else 0),(if x then 0 else 1,9,9),
         (9,9,if y then 0 else 1),(9,9,if z then 0 else 1)],pins) := by
  cases pass <;> cases x <;> cases y <;> cases z <;> rfl

private theorem teaching_model (pass x y z : Bool) :
    Pinned (conditioned (supporting pass,pins) candidates [x,y,z]) ↔ x = !pass := by
  rw [teaching_conditioned]
  constructor
  · rintro ⟨a,works,yes,no⟩
    have w := works _ List.mem_cons_self
    have q := works _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have agree := w.elim id id
    have same := q.elim id id
    cases pass <;> cases x <;> simp_all [pins]
  · intro agreesBit
    let a : Nat → Bool := fun v => if v == 9 then x else v == 0
    refine ⟨a,?_,rfl,rfl⟩
    intro t used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · cases pass <;> cases x <;> simp_all [rowHolds,a]
    · cases x <;> exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem teaching_decides (pass x y z : Bool) :
    Dominance.solve 1 (conditioned (supporting pass,pins) candidates [x,y,z]) =
      some (x == !pass) := by
  have few : (prepare (conditioned (supporting pass,pins) candidates [x,y,z])).2.length ≤ 1 := by
    rw [teaching_conditioned]
    cases pass <;> cases x <;> cases y <;> cases z <;> exact Nat.zero_le 1
  obtain ⟨b,result⟩ := one_obligation_total few
  have check : b = true ↔ (x == !pass) = true :=
    (Dominance.solve_sound result).trans ((teaching_model pass x y z).trans beq_iff_eq.symm)
  have eq : b = (x == !pass) := Bool.eq_iff_iff.mpr check
  simpa [eq] using result

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow
