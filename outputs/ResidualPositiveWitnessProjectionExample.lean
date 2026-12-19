import ResidualPositiveWitnessProjection

/-! Retaining the shared source value keeps two otherwise independent witness stars separate. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness

open Cslib.Logic.PL

private def joined : CNF Nat :=
  [[(5,true),(6,true),(7,true)],[(5,false),(0,true)],[(6,false),(1,true)],[(7,false),(2,true)],
   [(8,true),(9,true),(10,true)],[(8,false),(0,false)],[(9,false),(3,true)],[(10,false),(4,true)]]

private def phase (b : Bool) (v : Nat) : Bool := if v = 0 then b else v == 1

theorem shared_source_control :
    targets joined = [5,6,7,8,9,10] ∧ 0 ∈ inside joined ∧
    (project joined).eval (phase false) = true ∧ (project joined).eval (phase true) = false ∧
    (Components.compile joined).eval (phase false) = (Components.compile joined).eval (phase true) := by
  have selected : targets joined = [5,6,7,8,9,10] := by decide
  have sourceHidden : 0 ∈ inside joined := by decide
  refine ⟨selected,sourceHidden,?_,?_,?_⟩
  · let a (v : Nat) := ([1,6,8] : List Nat).contains v
    have model : joined.eval a = true := by decide
    have agree : ∀ v ∉ targets joined,a v = phase false v := by
      intro v off
      have six : v ≠ 6 := fun eq => off (eq.symm ▸ (by rw [selected]; decide : 6 ∈ targets joined))
      have eight : v ≠ 8 := fun eq => off (eq.symm ▸ (by rw [selected]; decide : 8 ∈ targets joined))
      by_cases zero : v = 0
      · subst v
        decide
      · by_cases one : v = 1 <;> simp [a,phase,zero,six,eight,one]
    exact (project_exact joined _).mpr ⟨a,agree,model⟩
  · apply Bool.eq_false_iff.mpr
    intro success
    obtain ⟨a,agree,model⟩ := (project_exact joined _).mp success
    have zero : a 0 = true := agree 0 (by rw [selected]; decide)
    have three : a 3 = false := agree 3 (by rw [selected]; decide)
    have four : a 4 = false := agree 4 (by rw [selected]; decide)
    have follows := (CNF.eval_eq_true_iff ..).mp model
    have eight := follows [(8,false),(0,false)] (by decide)
    have nine := follows [(9,false),(3,true)] (by decide)
    have ten := follows [(10,false),(4,true)] (by decide)
    have last := follows [(8,true),(9,true),(10,true)] (by decide)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,three,four] at eight nine ten
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,eight,nine,ten] at last
  · apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp used
    have different : v ≠ 0 := fun eq =>
      Components.compile_exterior hr hit (eq.symm ▸ sourceHidden)
    simp [phase,different]

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness
