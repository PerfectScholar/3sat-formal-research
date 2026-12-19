import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 21000
set_option maxHeartbeats 50000000

private def evenArm : Formula :=
  [[(0,false),(1,false),(4,true)],
   [(2,false),(3,true),(5,false)],
   [(6,true),(7,false),(8,false)],
   [(0,false),(2,true),(6,true)],
   [(1,true),(3,true),(7,false)],
   [(4,true),(5,true),(8,true)],
   [(0,true),(3,false),(8,false)],
   [(1,false),(5,false),(6,true)],
   [(4,false),(2,true),(7,false)],
   [(0,false),(5,false),(7,false)],
   [(1,false),(2,false),(8,false)],
   [(4,true),(3,true),(6,false)]]

private def oddArm : Formula :=
  [[(0,false),(1,false),(4,true)],
   [(2,false),(3,false),(5,true)],
   [(6,false),(7,true),(8,false)],
   [(0,true),(2,false),(6,true)],
   [(1,false),(3,true),(7,false)],
   [(4,false),(5,true),(8,true)],
   [(0,true),(3,true),(8,false)],
   [(1,true),(5,false),(6,false)],
   [(4,false),(2,true),(7,false)],
   [(0,true),(5,false),(7,true)],
   [(1,false),(2,false),(8,false)],
   [(4,true),(3,false),(6,false)]]

private def ports : Pins := (0,1,2,3)

private def renamed (p : Pins) (base x : Nat) : Nat :=
  if x == 0 then p.1 else if x == 1 then p.2.1 else if x == 2 then p.2.2.1
  else if x == 3 then p.2.2.2 else base+x

private def mount (p : Pins) (base : Nat) (f : Formula) : Formula := f.relabel (renamed p base)

private def left : Pins := (0,1,2,3)
private def middle : Pins := (2,3,4,5)
private def right : Pins := (0,1,4,5)

private def cycle (last : Formula) : Formula :=
  (mount left 10 evenArm ++ mount middle 20 evenArm) ++ mount right 30 last

private def consistent : Formula := cycle evenArm
private def inconsistent : Formula := cycle oddArm

theorem affine_cycle_supports :
    consistent.map (List.map Prod.fst) = inconsistent.map (List.map Prod.fst) := rfl

theorem affine_cycle_sat : consistent.NAESatisfiable := by
  let witness (v : Nat) : Bool :=
    if v < 6 then false else
      let localName := v % 10
      (288 : Nat).testBit (if localName == 4 then 2 else localName)
  exact ⟨witness,rfl⟩

private theorem evenArm_models (a : Nat → Bool) (model : evenArm.evalNAE a = true) :
    even (portValues (pinNames ports) a) = true := by
  change (!((a 0 ^^ a 1) ^^ (a 2 ^^ a 3))) = true
  simp only [evenArm,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model
  generalize a 0 = b0 at model ⊢
  generalize a 1 = b1 at model ⊢
  generalize a 2 = b2 at model ⊢
  generalize a 3 = b3 at model ⊢
  generalize a 4 = b4 at model
  generalize a 5 = b5 at model
  generalize a 6 = b6 at model
  generalize a 7 = b7 at model
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all <;>
    cases b4 <;> simp_all <;> cases b5 <;> simp_all <;> cases b6 <;> simp_all <;>
    cases b7 <;> simp_all

private theorem oddArm_models (a : Nat → Bool) (model : oddArm.evalNAE a = true) :
    even (portValues (pinNames ports) a) = false := by
  change (!((a 0 ^^ a 1) ^^ (a 2 ^^ a 3))) = false
  simp only [oddArm,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model
  generalize a 0 = b0 at model ⊢
  generalize a 1 = b1 at model ⊢
  generalize a 2 = b2 at model ⊢
  generalize a 3 = b3 at model ⊢
  generalize a 4 = b4 at model
  generalize a 5 = b5 at model
  generalize a 6 = b6 at model
  generalize a 7 = b7 at model
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all <;>
    cases b4 <;> simp_all <;> cases b5 <;> simp_all <;> cases b6 <;> simp_all <;>
    cases b7 <;> simp_all

private theorem pullback {p : Pins} {base : Nat} {f : Formula} {a : Nat → Bool}
    (model : (mount p base f).evalNAE a = true) : f.evalNAE (a ∘ renamed p base) = true := by
  rwa [mount,CNF.evalNAE_relabel] at model

theorem affine_cycle_unsat : ¬ inconsistent.NAESatisfiable := by
  rintro ⟨a,model⟩
  have first : (mount left 10 evenArm).evalNAE a = true := by
    simp only [inconsistent,cycle,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at model ⊢
    exact ⟨model.1.1.1,model.2.1.1⟩
  have second : (mount middle 20 evenArm).evalNAE a = true := by
    simp only [inconsistent,cycle,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at model ⊢
    exact ⟨model.1.1.2,model.2.1.2⟩
  have third : (mount right 30 oddArm).evalNAE a = true := by
    simp only [inconsistent,cycle,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at model ⊢
    exact ⟨model.1.2,model.2.2⟩
  have x := evenArm_models _ (pullback first)
  have y := evenArm_models _ (pullback second)
  have z := oddArm_models _ (pullback third)
  change (!((a 0 ^^ a 1) ^^ (a 2 ^^ a 3))) = true at x
  change (!((a 2 ^^ a 3) ^^ (a 4 ^^ a 5))) = true at y
  change (!((a 0 ^^ a 1) ^^ (a 4 ^^ a 5))) = false at z
  generalize (a 0 ^^ a 1) = u at x z
  generalize (a 2 ^^ a 3) = v at x y
  generalize (a 4 ^^ a 5) = w at y z
  cases u <;> cases v <;> cases w <;> simp_all

theorem nonaffine_three_points :
    decode [(false,false,false),(false,false,true),(false,true,false)] = none := by decide +kernel

theorem protected_private_blocks_rejected :
    pool (([⟨[14],true⟩],mount left 10 evenArm),left) = [] := by decide +kernel

private def expected (odd : Bool) : XORSAT.System :=
  [⟨[0,1,2,3],false⟩,⟨[2,3,4,5],false⟩,⟨[0,1,4,5],odd⟩]

#guard verdict ([⟨[0,1],false⟩],[[(0,true),(1,true)]]) == some false

#eval show IO Unit from do
  let positive := close consistent
  let negative := close inconsistent
  let arrived (s : Board) (odd : Bool) : Bool :=
    s.2.isEmpty && s.1.length == 3 && (expected odd).all (fun r => s.1.contains r)
  let replay := (arrived positive false,arrived negative true,verdict positive,verdict negative)
  unless replay == (true,true,some true,some false) do
    throw (IO.userError (reprStr (positive,negative,replay)))
  IO.println (reprStr (positive,negative,replay))

#print axioms affine_cycle_supports
#print axioms affine_cycle_sat
#print axioms affine_cycle_unsat
#print axioms nonaffine_three_points
#print axioms protected_private_blocks_rejected

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine
