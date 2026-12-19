
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeOrientationNative
import ResidualCyclicWindowRelativeBinaryComponentRankNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

abbrev Pieces := AffineObservationRank.Components.pieces

theorem piece_width {p q : State} (width : ∀ r ∈ q.2, r.length ≤ 2)
    (member : p ∈ Pieces q) : ∀ r ∈ p.2, r.length ≤ 2 := by
  have taken : p ∈ ComponentRank.pieces q ([] : Rows) := by
    simpa [ComponentRank.pieces,ComponentRank.enriched] using member
  exact ComponentRank.pieces_width width taken

def solvePieces (cap : Nat) (q : State) : Option Bool :=
  GuardFactor.collect ((Pieces q).map (Boundary.finish cap))

theorem solvePieces_exact {cap : Nat} {q : State} {b : Bool} (width : ∀ r ∈ q.2, r.length ≤ 2)
    (out : solvePieces cap q = some b) : b = true ↔ Satisfiable q := by
  let answers := (Pieces q).map (Boundary.finish cap)
  have pieces := AffineObservationRank.Components.pieces_sat q
  change GuardFactor.collect answers = some b at out
  by_cases no : answers.any (· == some false) = true
  · have bit : false = b := by simpa [GuardFactor.collect,no] using out
    subst b
    obtain ⟨_,listed,verdict⟩ := List.any_eq_true.mp no
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    have this : ¬ Satisfiable p := fun model =>
      Bool.noConfusion ((Boundary.finish_exact (piece_width width used) (beq_iff_eq.mp verdict)).mpr model)
    exact iff_of_false Bool.false_ne_true fun model => this (pieces.mp model p used)
  · by_cases yes : answers.all (· == some true) = true
    · have bit : true = b := by simpa [GuardFactor.collect,no,yes] using out
      subst b
      refine iff_of_true rfl (pieces.mpr fun p used => ?_)
      have verdict := beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used))
      exact (Boundary.finish_exact (piece_width width used) verdict).mp rfl
    · simp [GuardFactor.collect,no,yes] at out

def Available (cap : Nat) (p : State) : Prop :=
  let known := AffineWidthTwo.consequences p.1
  let q := Boundary.frame p known
  Implication.implies (known,p.1) = true ∨
    ¬ XORSAT.Satisfiable (q.1 ++ AffineFrameConsequences.hull q.2) ∨
      ∃ chosen, chosen.length ≤ cap ∧
        AffineRelativeBasis.Presents (AffineFrameConsequences.hull q.2) q.1 chosen

theorem solvePieces_domain {cap : Nat} {q : State} (width : ∀ r ∈ q.2, r.length ≤ 2) :
    (solvePieces cap q).isSome = true ↔
      (∃ p ∈ Pieces q, Boundary.finish cap p = some false) ∨ ∀ p ∈ Pieces q, Available cap p := by
  let replies := (Pieces q).map (Boundary.finish cap)
  change (GuardFactor.collect replies).isSome = true ↔ _
  have anyFalse : replies.any (· == some false) = true ↔ ∃ p ∈ Pieces q, Boundary.finish cap p = some false := by
    simp [replies,List.any_eq_true]
  have ready (p : State) (hp : p ∈ Pieces q) :
      (Boundary.finish cap p).isSome = true ↔ Available cap p :=
    Boundary.finish_domain cap p (piece_width width hp)
  by_cases negative : replies.any (· == some false) = true
  · simp [GuardFactor.collect,negative,anyFalse.mp negative]
  · have no : ¬ ∃ p ∈ Pieces q,Boundary.finish cap p = some false := fun h => negative (anyFalse.mpr h)
    simp only [GuardFactor.collect,ite_eq_right negative,no,false_or]
    constructor
    · intro answered p hp
      have all : replies.all (· == some true) = true := by
        cases h : replies.all (· == some true) <;> simp_all
      have hit := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hp))
      exact (ready p hp).mp (by simp [hit])
    · intro every
      have all : replies.all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro b used
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
        obtain ⟨value,hit⟩ := Option.isSome_iff_exists.mp ((ready p hp).mpr (every p hp))
        cases value
        · exact (no ⟨p,hp,hit⟩).elim
        · simp [hit]
      simp [all]

theorem available_of_rows {cap : Nat} {p : State} (count : p.1.length ≤ cap) : Available cap p :=
  .inr (.inr ⟨p.1,count,fun _ _ => Iff.rfl⟩)

theorem solvePieces_ready {cap : Nat} {q : State} (width : ∀ r ∈ q.2, r.length ≤ 2)
    (fits : ∀ p ∈ Pieces q, Available cap p) : (solvePieces cap q).isSome = true :=
  (solvePieces_domain width).mpr (.inr fits)

def bankSize (n : Nat) : Nat := 2*(1+n+n^2)

theorem bank_cost_exact (g : Rows) :
    (AffineWidthTwo.candidates g).length = bankSize (XORSAT.labels g).length :=
  AffineWidthTwo.candidates_count g

theorem separate_banks_fewer {left right : Nat} (lo : 0 < left) (hi : 0 < right) :
    bankSize left + bankSize right < bankSize (left+right) := by
  unfold bankSize
  have positive : 0 < left*right := Nat.mul_pos lo hi
  nlinarith

private theorem joined_exact {l r : Option Bool} {L R : Prop} {b : Bool}
    (hl : ∀ x, l = some x → (x = true ↔ L))
    (hr : ∀ x, r = some x → (x = true ↔ R))
    (got : merge (l,r) = some b) : b = true ↔ L ∨ R := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]

def branch (cap n : Nat) (phase : Bool) (g : Rows) : Option Bool :=
  solvePieces cap (reduced n phase g)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    let n := Boundary.header s
    let first := branch cap n false s.1
    if first == some true then some true else merge (first,branch cap n true s.1)
  else none

theorem attempt_eq_merge (cap : Nat) (s : State) :
    attempt cap s = if recognized s then
      merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
    else none := by
  by_cases yes : recognized s = true
  · cases first : branch cap (Boundary.header s) false s.1 with
    | none => simp [attempt,yes,first]
    | some value => cases value <;> simp [attempt,yes,first,merge]
  · simp [attempt,yes]

theorem branch_exact {cap n : Nat} {phase : Bool} {g : Rows} {b : Bool}
    (out : branch cap n phase g = some b) : b = true ↔ Satisfiable (reduced n phase g) :=
  solvePieces_exact (q := reduced n phase g) (formula_width n phase) out

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt_eq_merge,ite_eq_left yes] using hit
    exact (joined_exact (fun _ => branch_exact) (fun _ => branch_exact) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

theorem attempt_ready {cap : Nat} {s : State} (ok : Supported s)
    (small : ∀ phase, ∀ p ∈ Pieces (reduced (Boundary.header s) phase s.1), Available cap p) :
    (attempt cap s).isSome = true := by
  have yes := (recognized_exact s).mpr ok
  have one (phase : Bool) : (branch cap (Boundary.header s) phase s.1).isSome = true :=
    solvePieces_ready (q := reduced (Boundary.header s) phase s.1)
      (formula_width (Boundary.header s) phase) (small phase)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (one false)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (one true)
  cases b <;> cases c <;> simp [attempt_eq_merge,yes,hb,hc,merge]

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => Orientation.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Orientation.solveMixed_exact) hit

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : Orientation.solveMixed cap s = some b) : solveMixed cap s = some b := by
  cases found : attempt cap s with
  | none => simpa [solveMixed,found] using old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact found).trans (Orientation.solveMixed_exact old).symm)
    simpa [solveMixed,found] using congrArg some eq

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  attempt cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (attempt_exact hit).trans (TwoEdgePaths.image_exact f)

theorem image_admitted (f : CNF Nat) : Supported (TwoEdgePaths.image f) := by
  obtain ⟨n,outer,_,_,shape⟩ := TwoEdgePaths.image_supported f
  rw [shape, ← recognized_exact]
  apply recognized_of_implication (n := n) rfl
  intro a model e he
  exact model e (List.mem_append_right _ (List.mem_append_right _ he))

#print axioms piece_width
#print axioms solvePieces_exact
#print axioms solvePieces_domain
#print axioms bank_cost_exact
#print axioms separate_banks_fewer
#print axioms attempt_exact
#print axioms attempt_ready
#print axioms tryCNF_exact
#print axioms image_admitted
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component
