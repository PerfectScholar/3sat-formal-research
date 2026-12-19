import ResidualNAEQuadraticCliqueTwoClassesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 5600000

private def paired (r : Clause Nat) : CNF Nat := [r,r.map flipLiteral]

private def mix (a b : List Nat) : CNF Nat :=
  (pairs a).flatMap (fun p => b.flatMap fun z => paired [(p.1,true),(p.2,true),(z,true)])

private def homogeneous (a : List Nat) : CNF Nat :=
  (tails a).flatMap fun (x,tail) => (pairs tail).flatMap fun (y,z) => paired [(x,true),(y,true),(z,true)]

def twoColour (n m : Nat) : CNF Nat :=
  let a := List.range n
  let b := (List.range m).map (n+·)
  mix a b ++ mix b a

private def sat : CNF Nat := twoColour 5 5
private def unsat : CNF Nat := sat ++ homogeneous (List.range 5)

private def shape (f : CNF Nat) := (compile f).map fun e =>
  let m := discover (Budget.normalize e).2
  (f.length,e.2.length,m.1.1.length,m.1.2.length,m.2)

private def signed : Model := (([0,1,2],[3,4,5]),0,-2,3)

private def changed (m : Model) : List Coupling :=
  (rows m).map fun r => if r.1 == (0,3) then (r.1,r.2+1) else r

theorem decided_original_exact {f : CNF Nat} {e : Energy} {b : Bool}
    (fromRaw : compile f = some e) (reply : fast e = some b) : b = true ↔ f.Satisfiable := by
  have accepted : solve f = some b := by simp [solve,fromRaw,run,reply]
  exact solve_exact accepted

theorem rank_one_requires_product {d aa bb ab u₁ u₂ v₁ v₂ : Int} (scale : d ≠ 0)
    (left : d*aa = u₁*u₂) (right : d*bb = v₁*v₂)
    (cross₁ : d*ab = u₁*v₁) (cross₂ : d*ab = u₂*v₂) : aa*bb = ab*ab := by
  apply mul_left_cancel₀ (mul_ne_zero scale scale)
  calc
    (d*d)*(aa*bb) = (d*aa)*(d*bb) := by ring
    _ = (u₁*u₂)*(v₁*v₂) := by rw [left,right]
    _ = (u₁*v₁)*(u₂*v₂) := by ring
    _ = (d*d)*(ab*ab) := by rw [← cross₁,← cross₂]; ring

theorem replay_weights_exclude_rank_one {d u₁ u₂ v₁ v₂ : Int} (scale : d ≠ 0)
    (left : d*10 = u₁*u₂) (right : d*10 = v₁*v₂)
    (cross₁ : d*16 = u₁*v₁) (cross₂ : d*16 = u₂*v₂) : False := by
  have eq := rank_one_requires_product scale left right cross₁ cross₂
  norm_num at eq

#guard shape sat == some (200,45,5,5,(10,10,16))
#guard (compile sat).bind fast = some true
#guard (compile unsat).bind fast = some false
#guard solve sat = some true
#guard solve unsat = some false
#guard fast (-33,rows signed) = some true
#guard fast (-34,rows signed) = some false
#guard fast (-33,changed signed) = none

#eval (shape sat,shape unsat,(compile sat).bind fast,(compile unsat).bind fast)

#print axioms decided_original_exact
#print axioms replay_weights_exclude_rank_one

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses.Controls
