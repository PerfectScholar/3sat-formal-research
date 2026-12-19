import ResidualUnitBankAdaptiveSharedGateMajorityPocketPairCofactorFamily
import ResidualUnitBankAdaptiveSharedGateMajorityPocketTernaryShorteningControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Controls

open Cslib.Logic.PL Cslib.Complexity
open Family (target)

set_option maxHeartbeats 1600000
set_option maxRecDepth 3600

theorem folds_complementary_pair : step Shortening.Controls.sharedPair =
    [[(0,true),(1,true)],[(0,true),(1,true)]] := by decide +kernel

theorem complementary_pair_decided : run Shortening.Controls.sharedPair = some true := by decide +kernel

abbrev Word := Bool × Bool × Bool

def words : List Word :=
  [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map fun z => (x,y,z)

def fresh (w : Word) : Nat := 6 + (if w.1 then 4 else 0) + (if w.2.1 then 2 else 0) + (if w.2.2 then 1 else 0)

def leftRow (w : Word) : Clause Nat := [(0,true),(3,w.1),(fresh w,true)]
def rightRow (w : Word) : Clause Nat := [(fresh w,false),(4,w.2.1),(5,w.2.2)]
def hard : CNF Nat := [[(0,true),(1,true),(2,true)]] ++ words.flatMap fun w => [leftRow w,rightRow w]

theorem hard_satisfiable : hard.Satisfiable :=
  ⟨fun v => v == 0,by decide +kernel⟩

theorem hard_refutes_pair {a : Nat → Bool} (zero : a 0 = false) (model : hard.eval a = true) : False := by
  let w : Word := (!a 3,!a 4,!a 5)
  have member : w ∈ words := by
    cases h₃ : a 3 <;> cases h₄ : a 4 <;> cases h₅ : a 5 <;> simp [w,words,h₃,h₄,h₅]
  have left : leftRow w ∈ hard := List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,member,by simp⟩)
  have right : rightRow w ∈ hard := List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,member,by simp⟩)
  have picked := (CNF.eval_eq_true_iff ..).mp model
  have on : a (fresh w) = true := by
    simpa [leftRow,w,Clause.eval_cons,Literal.eval,zero] using (picked _ left)
  have off : a (fresh w) = false := by
    simpa [rightRow,Clause.eval_cons,Literal.eval,show w.2.1 = !a 4 from rfl,show w.2.2 = !a 5 from rfl] using
      (picked _ right)
  exact Bool.false_ne_true (off.symm.trans on)

theorem hard_cofactor_is_unsat : ¬ (cofactor hard target).Satisfiable := by
  rintro ⟨a,yes⟩
  have model := (CNF.eval_restrictList hard (pins target) a).symm ▸ yes
  exact hard_refutes_pair (a := CNF.applyAssignList (pins target) a) (by rfl) model

private abbrev hardBinary := CrossDenials.smallRows (cofactor hard target)

private def trial (w : Word) (aux onFour onFive : Bool) (v : Nat) : Bool :=
  if v = fresh w then aux
  else if v = 3 then w.1 else if v = 4 then onFour else if v = 5 then onFive else true

private theorem trial_cells (w : Word) (aux u v : Bool) :
    hardBinary.eval (trial w aux u v) = true ∧
    trial w aux u v (fresh w) = aux ∧ trial w aux u v 4 = u ∧ trial w aux u v 5 = v := by
  revert w aux u v
  decide +kernel

private theorem hard_row_fixed (w : Word) : Shortening.cut hardBinary (rightRow w) = rightRow w := by
  have small : Shortening.Binary hardBinary := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  let x : Shortening.Lit := (fresh w,false)
  let y : Shortening.Lit := (4,w.2.1)
  let z : Shortening.Lit := (5,w.2.2)
  have xy : Shortening.single hardBinary x y z = true := by
    obtain ⟨ok,aux,u,v⟩ := trial_cells w true (!w.2.1) w.2.2
    apply (Shortening.single_iff small x y z).mpr
    exact ⟨_,ok,by simp [x,Literal.eval,aux],by simp [y,Literal.eval,u],by simp [z,Literal.eval,v]⟩
  have xz : Shortening.single hardBinary x z y = true := by
    obtain ⟨ok,aux,u,v⟩ := trial_cells w true w.2.1 (!w.2.2)
    apply (Shortening.single_iff small x z y).mpr
    exact ⟨_,ok,by simp [x,Literal.eval,aux],by simp [z,Literal.eval,v],by simp [y,Literal.eval,u]⟩
  have yz : Shortening.single hardBinary y z x = true := by
    obtain ⟨ok,aux,u,v⟩ := trial_cells w false (!w.2.1) (!w.2.2)
    apply (Shortening.single_iff small y z x).mpr
    exact ⟨_,ok,by simp [y,Literal.eval,u],by simp [z,Literal.eval,v],by simp [x,Literal.eval,aux]⟩
  change Shortening.cut hardBinary [x,y,z] = [x,y,z]
  simp only [Shortening.cut,xy,xz,yz,ite_true]

theorem hard_pass_is_fixed : Shortening.step (cofactor hard target) = cofactor hard target := by
  have shapes : ∀ r ∈ cofactor hard target,r.length ≤ 2 ∨ r ∈ words.map rightRow := by decide +kernel
  unfold Shortening.step
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro r hr
  rcases shapes r hr with short | long
  · exact Shortening.cut_keeps_short _ short
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp long
    exact hard_row_fixed w

theorem hard_escapes_pair_query : rejects hard target = false := by
  unfold rejects core
  rw [Shortening.close,Function.iterate_fixed hard_pass_is_fixed]
  have small : Shortening.Binary hardBinary := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have sat : hardBinary.Satisfiable := ⟨_,(trial_cells (false,false,false) true true true).1⟩
  exact congrArg Bool.not ((TwoSAT.solve_eq_true_iff hardBinary).mpr ⟨small,sat⟩)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Controls
