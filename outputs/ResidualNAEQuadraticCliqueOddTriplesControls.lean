import ResidualNAEQuadraticCliqueOddTriplesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples.Controls

open Iteration (Feasible)

private def huge : Nat := 2^80+5

private def seed (target : Int) : Energy :=
  (target,[((7,128),3),((7,huge),-2),((128,huge),1)])

private def clone (target : Int) : Energy := expand (seed target)

private def inspect (e : Energy) :=
  let normalized := Budget.normalize e
  ParityQuotient.reduce (expand e) |>.map (fun r =>
    (r.1 == normalized.1, fits normalized.2 (r.2.map lowerRow),
      (liveNames r.2).length, r.2.length))

theorem original_yes : Feasible (seed (-6)) := by
  refine ⟨fun v => decide (v ≠ 128),?_⟩
  norm_num [seed,energyCost,couplingCost,product,spin,huge]

theorem original_no : ¬ Feasible (seed (-7)) := by
  intro ⟨a,h⟩
  have costs : (-6 : ℚ) ≤ energyCost a (seed (-7)).2 := by
    cases a7 : a 7 <;> cases a128 : a 128 <;> cases aHuge : a huge <;>
      norm_num [seed,energyCost,couplingCost,product,spin,a7,a128,aHuge]
  change energyCost a (seed (-7)).2 ≤ (-7 : ℚ) at h
  linarith

theorem opposites : Feasible (clone (-6)) ∧ ¬ Feasible (clone (-7)) :=
  ⟨(expand_exact _).mpr original_yes,fun h => original_no ((expand_exact _).mp h)⟩

#guard (clone (-6)).2.length == 36
#guard (liveNames (clone (-6)).2).length == 9
#guard (discover (clone (-6)).2).map (fun b => b.1.length) == [3,3,3]
#guard retract (clone (-6)) == Budget.normalize (seed (-6))
#guard retract (clone (-7)) == Budget.normalize (seed (-7))
#guard imageCheck (clone (-6))
#guard !imageCheck (-6,(clone (-6)).2.tail)
#guard inspect (seed (-6)) == some (true,true,3,3)
#guard inspect (seed (-7)) == some (true,true,3,3)

#eval ((clone (-6)).2.length,(liveNames (clone (-6)).2).length,inspect (seed (-6)),inspect (seed (-7)))
#eval (imageCheck (clone (-6)),imageCheck (-6,(clone (-6)).2.tail))

#print axioms opposites

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples.Controls
