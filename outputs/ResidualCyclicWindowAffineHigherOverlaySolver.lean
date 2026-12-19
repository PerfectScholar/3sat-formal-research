import ResidualCyclicWindowAffineHigherOverlay

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15500

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  if CutStream.rejects s then some false
  else
    let plan := prepare s
    plan.2.bind fun gs => (CutStream.runOn cap plan.1 gs).bind CutStream.finish

private theorem checked_body {s : State} {gs : Blocks} (perm : gs.Perm (Marginal.layout s))
    (nonempty : [] ∉ s.2) (a : Nat → Bool) :
    (CutStream.suffixBody (prepare s).1 gs).eval a = s.2.eval a := by
  calc
    (CutStream.suffixBody (prepare s).1 gs).eval a = (CutStream.suffixBody s gs).eval a := rfl
    _ = (CutStream.suffixBody s (Marginal.layout s)).eval a := by
      apply Bool.eq_iff_iff.mpr
      rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
      have h (r : Clause Nat) :
          r ∈ CutStream.suffixBody s gs ↔ r ∈ CutStream.suffixBody s (Marginal.layout s) := by
        simp only [CutStream.suffixBody,List.mem_flatMap,perm.mem_iff]
      simp only [h]
    _ = s.2.eval a := CutStream.body_of_layout s nonempty a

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
    cases scheduled : (prepare s).2 with
    | none => simp [solveResidual,denied,scheduled] at hit
    | some gs =>
      have perm := prepare_perm scheduled
      have swap {u v : Names} (h : CutStream.Apart u v) : CutStream.Apart v u :=
        fun x hx hs => h x hs hx
      have apart := (perm.pairwise_iff swap).mpr (CutStream.layout_apart s)
      have live : XORSAT.Satisfiable (prepare s).1.1 := by
        obtain ⟨a,on⟩ := (XORSAT.solve_eq_true_iff _).mp gate.2
        exact ⟨a,(augmented_rows s a).mpr on⟩
      cases ran : CutStream.runOn cap (prepare s).1 gs with
      | none => simp [solveResidual,denied,scheduled,ran] at hit
      | some out =>
        have done : CutStream.finish out = some b := by
          simpa [solveResidual,denied,scheduled,ran] using hit
        have found := CutStream.runOn_invariant live
          (fun r hr => width r hr)
          (fun g hg => CutStream.layout_local (s := s) (perm.mem_iff.mp hg)) apart ran
        refine (CutStream.finish_exact found done).trans (exists_congr fun a => ?_)
        exact (augmented_rows s a).and (by rw [checked_body perm nonempty a])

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
  (attempt cap s).orElse fun _ => PathOrder.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => PathOrder.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay
