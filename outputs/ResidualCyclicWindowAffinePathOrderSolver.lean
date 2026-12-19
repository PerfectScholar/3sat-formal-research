import ResidualCyclicWindowAffinePathOrder

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)

set_option maxHeartbeats 1250000
set_option maxRecDepth 15500

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  if CutStream.rejects s then some false
  else (suggest s).bind fun gs => (CutStream.runOn cap s gs).bind CutStream.finish

private theorem body_reordered {s : State} {gs : Blocks} (perm : gs.Perm (Marginal.layout s))
    (a : Nat → Bool) :
    (CutStream.suffixBody s gs).eval a = (CutStream.suffixBody s (Marginal.layout s)).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  have same (r : Clause Nat) : r ∈ CutStream.suffixBody s gs ↔ r ∈ CutStream.suffixBody s (Marginal.layout s) := by
    simp only [CutStream.suffixBody,List.mem_flatMap,perm.mem_iff]
  simp only [same]

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases denied : CutStream.rejects s = true
  · exact CutStream.solveResidual_exact (cap := cap) width (by
      simpa only [solveResidual,CutStream.solveResidual,denied,ite_true] using hit)
  · have gate : s.2.any List.isEmpty = false ∧ XORSAT.solve s.1 = true := by
      cases h : s.2.any List.isEmpty <;> cases x : XORSAT.solve s.1 <;>
        simp_all [CutStream.rejects]
    have nonempty : [] ∉ s.2 := fun h => Bool.false_ne_true
      (gate.1.symm.trans (List.any_eq_true.mpr ⟨[],h,rfl⟩))
    cases ord : suggest s with
    | none => simp [solveResidual,denied,ord] at hit
    | some gs =>
      have ordered := suggest_perm ord
      cases ran : CutStream.runOn cap s gs with
      | none => simp [solveResidual,denied,ord,ran] at hit
      | some out =>
        have done : CutStream.finish out = some b := by simpa [solveResidual,denied,ord,ran] using hit
        have feasible := CutStream.runOn_bounds ((XORSAT.solve_eq_true_iff _).mp gate.2) width ordered ran
        exact (CutStream.finish_exact feasible done).trans (exists_congr fun a => by
          simp only [body_reordered ordered a,CutStream.body_of_layout s nonempty a])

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
  (attempt cap s).orElse fun _ => CutStream.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => CutStream.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder
