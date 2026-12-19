import ResidualCyclicWindowAffineZeroSeams

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1350000
set_option maxRecDepth 15500

abbrev Reply := Option Bool

def splitSolve (cap : Nat) (ps : List State) : Reply :=
  GuardFactor.collect (ps.map (Overlay.solveResidual cap))

def solveResidual (cap : Nat) (s : State) : Reply :=
  let ps := packets s
  if ps.length ≤ 2 then Overlay.solveResidual cap s else splitSolve cap ps

theorem splitSolve_exact {cap : Nat} {ps : List State} {b : Bool}
    (width : ∀ p ∈ ps,∀ r ∈ p.2,r.length ≤ 2) (hit : splitSolve cap ps = some b) :
    b = true ↔ ∀ p ∈ ps,Satisfiable p := by
  let rs := ps.map (Overlay.solveResidual cap)
  by_cases no : rs.any (· == some false) = true
  · have bval : false = b := by simpa [splitSolve,GuardFactor.collect,rs,no] using hit
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    intro all
    obtain ⟨answer,inList,negative⟩ := List.any_eq_true.mp no
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inList
    exact Bool.false_ne_true ((Overlay.solveResidual_exact (width p hp) (beq_iff_eq.mp negative)).mpr (all p hp))
  · by_cases yes : rs.all (· == some true) = true
    · have bval : true = b := by simpa [splitSolve,GuardFactor.collect,rs,no,yes] using hit
      subst b
      refine iff_of_true rfl ?_
      intro p hp
      have accepted := List.all_eq_true.mp yes _ (List.mem_map_of_mem (f := Overlay.solveResidual cap) hp)
      exact (Overlay.solveResidual_exact (width p hp) (beq_iff_eq.mp accepted)).mp rfl
    · simp [splitSolve,GuardFactor.collect,rs,no,yes] at hit

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases few : (packets s).length ≤ 2
  · exact Overlay.solveResidual_exact width (by simpa [solveResidual,few] using hit)
  · have localAnswers : splitSolve cap (packets s) = some b := by
      simpa [solveResidual,few] using hit
    exact (splitSolve_exact (fun _ used => packets_width width used) localAnswers).trans (packets_exact s).symm

theorem splitSolve_admission {cap : Nat} {ps : List State} :
    (splitSolve cap ps).isSome = true ↔
      (∃ p ∈ ps, Overlay.solveResidual cap p = some false) ∨
        (∀ p ∈ ps, Overlay.solveResidual cap p = some true) := by
  let rs := ps.map (Overlay.solveResidual cap)
  have anyBad : rs.any (· == some false) = true ↔
      ∃ p ∈ ps, Overlay.solveResidual cap p = some false := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨o,ho,bad⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
      exact ⟨p,hp,beq_iff_eq.mp bad⟩
    · rintro ⟨p,hp,bad⟩
      exact ⟨_,List.mem_map_of_mem (f := Overlay.solveResidual cap) hp,beq_iff_eq.mpr bad⟩
  have allGood : rs.all (· == some true) = true ↔
      ∀ p ∈ ps, Overlay.solveResidual cap p = some true := by
    simp only [rs,List.all_eq_true,List.forall_mem_map,beq_iff_eq]
  change (GuardFactor.collect rs).isSome = true ↔ _
  rw [← anyBad,← allGood]
  by_cases bad : rs.any (· == some false) = true
  · simp [GuardFactor.collect,bad]
  · by_cases good : rs.all (· == some true) = true
    · simp [GuardFactor.collect,bad,good]
    · simp [GuardFactor.collect,bad,good]

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]
    exact (joined (each false) (each true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => Overlay.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Overlay.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms splitSolve_exact
#print axioms solveResidual_exact
#print axioms splitSolve_admission
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam
