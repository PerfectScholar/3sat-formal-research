import ResidualAffinePhaseMaskGramDifferenceRun
import ResidualAffinePhaseMaskGramDifferenceBarrier
import ResidualAffinePhaseMaskGramHullControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

set_option maxRecDepth 14000
set_option maxHeartbeats 3300000

theorem three_points_recovers :
    Support.recognize Support.Controls.threePoints = none ∧
      ∃ out, recognize (Support.Controls.threePoints,1) = some out := by
  refine ⟨Support.Controls.nonaffine_support_refuses,?_⟩
  exact recognize_complete (A := []) (B := Gram.Controls.origin)
    (fun _ _ => by simp [AffineSystem.Holds]) (fun _ => rfl)

def frame : Equations := [⟨[2,3,4],false⟩]

def gated (l : Literal Nat) : Row := [(0,true),(1,true),l]

def clauses (lastSign : Bool) : CNF Nat :=
  [gated (2,true),gated (3,true),gated (4,lastSign)]

def gateHole : Equations := [⟨[0],false⟩,⟨[1],false⟩] ++ frame

def query (lastSign : Bool) : Query := (frame,clauses lastSign)

private theorem gate_law (a : Assignment) (fit : frame.Holds a) :
    CNF.eval a (clauses true) = (a 0 || a 1) := by
  have parity : (a 2 + a 3 + a 4) = false := by
    have e : (AffineEquation.mk [2,3,4] false).Holds a := fit _ (by simp [frame])
    simpa [AffineEquation.Holds,add_assoc] using e
  cases u : a 0 <;> cases v : a 1 <;>
    simp [clauses,gated,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v]
  cases x : a 2 <;> cases y : a 3 <;> cases z : a 4 <;> simp_all [Bool.add_eq_xor]

private theorem gate_hole_exact (a : Assignment) :
    gateHole.Holds a ↔ a 0 = false ∧ a 1 = false ∧ frame.Holds a := by
  unfold gateHole
  rw [AffineRelativeBasis.holds_append]
  have gates : AffineSystem.Holds ([⟨[0],false⟩,⟨[1],false⟩] : Equations) a ↔
      a 0 = false ∧ a 1 = false := by simp [AffineSystem.Holds,AffineEquation.Holds]
  rw [gates]
  tauto

theorem gated_preserves_shell (a : Assignment) :
    value a (run frame (clauses true)) = value a (shell frame gateHole 1) := by
  classical
  rw [run_value,shell_value]
  have cut := gate_hole_exact a
  by_cases fit : frame.Holds a
  · rw [gate_law a fit]
    cases u : a 0 <;> cases v : a 1 <;> simp [indicator,cut,fit,u,v]
  · have no : ¬ gateHole.Holds a := fun h => fit (cut.mp h).2.2
    simp [indicator,fit,no]

theorem gated_recovers_shell : ∃ out, recognize (run frame (clauses true),1) = some out :=
  recognize_complete (fun _ on => ((AffineRelativeBasis.holds_append ..).mp on).2) gated_preserves_shell

def restored : Equations := [⟨[2],true⟩,⟨[3],true⟩] ++ gateHole

private theorem flipped_law (a : Assignment) (fit : frame.Holds a) :
    CNF.eval a (clauses false) = (a 0 || a 1 || (a 2 && a 3)) := by
  have parity : (a 2 + a 3 + a 4) = false := by
    have e : (AffineEquation.mk [2,3,4] false).Holds a := fit _ (by simp [frame])
    simpa [AffineEquation.Holds,add_assoc] using e
  cases u : a 0 <;> cases v : a 1 <;>
    simp [clauses,gated,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v]
  cases x : a 2 <;> cases y : a 3 <;> cases z : a 4 <;> simp_all [Bool.add_eq_xor]

theorem flipped_has_three_nested_terms (a : Assignment) :
    value a (run frame (clauses false)) = value a (shell frame gateHole 1 ++ [(restored,1)]) := by
  classical
  rw [run_value,value_append,shell_value]
  have cut := gate_hole_exact a
  have sub : restored.Holds a ↔ a 2 = true ∧ a 3 = true ∧ gateHole.Holds a := by
    unfold restored
    rw [AffineRelativeBasis.holds_append]
    have bits : AffineSystem.Holds ([⟨[2],true⟩,⟨[3],true⟩] : Equations) a ↔
        a 2 = true ∧ a 3 = true := by simp [AffineSystem.Holds,AffineEquation.Holds]
    rw [bits]
    tauto
  by_cases fit : frame.Holds a
  · rw [flipped_law a fit]
    cases u : a 0 <;> cases v : a 1 <;> cases x : a 2 <;> cases y : a 3 <;>
      simp [indicator,sub,cut,fit,u,v,x,y]
  · have no : ¬ gateHole.Holds a := fun h => fit (cut.mp h).2.2
    have none : ¬ restored.Holds a := fun h => no (sub.mp h).2.2
    simp [indicator,fit,no,none]

def cube (a : Assignment) (x y z : Bool) : Assignment
  | 0 => x
  | 1 => y
  | 2 => z
  | n => a n

theorem cube_twist (a : Assignment) (x y z x' y' z' x'' y'' z'' : Bool) :
    Support.twist (cube a x y z) (cube a x' y' z') (cube a x'' y'' z'') =
      cube a (x+x'+x'') (y+y'+y'') (z+z'+z'') := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        change a (i+3)+a (i+3)+a (i+3) = a (i+3)
        cases a (i+3) <;> decide

theorem cube_reads (a : Assignment) : cube a (a 0) (a 1) (a 2) = a := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

private theorem star_spans {F : Equations} {a : Assignment} {b : Bool}
    (root : F.Holds (cube a b b b)) (x : F.Holds (cube a (!b) b b))
    (y : F.Holds (cube a b (!b) b)) (z : F.Holds (cube a b b (!b))) : F.Holds a := by
  have xy := Support.twist_holds root x y
  have xz := Support.twist_holds root x z
  have yz := Support.twist_holds root y z
  rw [cube_twist] at xy xz yz
  have xyz := Support.twist_holds root xy z
  rw [cube_twist] at xyz
  have corners (u v w : Bool) : F.Holds (cube a u v w) := by
    cases b <;> cases u <;> cases v <;> cases w <;>
      first | exact root | exact x | exact y | exact z | exact xy | exact xz | exact yz | exact xyz
  simpa only [cube_reads] using corners (a 0) (a 1) (a 2)


def weightOne : CNF Nat := [[(0,false),(1,false)],[(0,false),(2,false)],[(1,false),(2,false)]]

def smallCube : Table := run [] weightOne

private theorem cube_value (a : Assignment) :
    value a smallCube = if (!a 0 || !a 1) && (!a 0 || !a 2) && (!a 1 || !a 2) then 1 else 0 := by
  classical
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [smallCube,weightOne,run_value,indicator,AffineSystem.Holds,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z]

theorem weight_one_both_spans :
    Spans [] (fun a => value a smallCube ≠ 0) ∧ Spans [] (fun a => ¬ value a smallCube ≠ 0) := by
  constructor
  · intro F contained a _
    apply star_spans (a := a) (b := false) <;>
      apply contained _ (by simp [AffineSystem.Holds]) <;> simp [cube_value,cube]
  · intro F contained a _
    apply star_spans (a := a) (b := true) <;>
      apply contained _ (by simp [AffineSystem.Holds]) <;> simp [cube_value,cube]

theorem weight_one_has_no_alternation (levels : List Equations) :
    ¬ ∀ a, alternates levels a ↔ value a smallCube ≠ 0 := by
  have live : XORSAT.Satisfiable ([] : Equations) :=
    ⟨fun _ => false,by simp [AffineSystem.Holds]⟩
  intro law
  exact alternating_barrier live levels _ weight_one_both_spans.1 weight_one_both_spans.2 (fun a _ => law a)

theorem weight_one_has_no_shell :
    ¬ ∃ A B, Nested A B ∧ ∀ a, value a smallCube = value a (shell A B 1) := by
  classical
  rintro ⟨A,B,nested,law⟩
  apply weight_one_has_no_alternation [A,B]
  intro a
  rw [law a,shell_value]
  by_cases ha : A.Holds a
  · by_cases hb : B.Holds a <;> simp [alternates,indicator,ha,hb]
  · have noB : ¬ B.Holds a := fun on => ha (nested a on)
    simp [alternates,indicator,ha,noB]

theorem rejects_weight_one : recognize (smallCube,1) = none := by
  cases h : recognize (smallCube,1) with
  | none => rfl
  | some out => exact (weight_one_has_no_shell ((recognizes_exactly smallCube 1).mp ⟨out,h⟩)).elim

-- Executable route comparisons, in addition to the kernel theorems.
#guard (Support.bounded 2100 (query true)).isNone
#guard (bounded 2100 (query true)).map List.length == some 2
#guard decideBounded 2100 (query true) == some true
#guard (recognize (run frame (clauses false),1)).isNone

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Controls
