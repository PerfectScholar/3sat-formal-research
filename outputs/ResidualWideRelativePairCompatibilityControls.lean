import ResidualWideRelativeContextElimination
import ResidualWideRelativeCompatibilityClosureControls

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Controls

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open CompatibilityClosure.Controls (rails twisted path fixture)

def triangle (sign : Bool) : CNF Nat :=
  path ++ [[(2,false),(0,false)],[(5,false),(6,true)],[(3,false),(6,sign)]]

private def old (frame : CNF Nat) : Option Bool :=
  let oracle := build frame
  CompatibilityClosure.inspect oracle (CompatibilityClosure.close oracle rails)

/-- info: (none, none, some false, some true, some false, some true, some true) -/
#guard_msgs in
#eval (old (triangle false),old (triangle true),
  decideDomains (build (triangle false)) rails,decideDomains (build (triangle true)) rails,
  decideDomains (build twisted) rails,
  decide (fixture false),ContextElimination.decide 2 (fixture false))

def ringRows (n : Nat) : CompatibilityClosure.Domains :=
  (List.range n).map fun i => [[(i,true),(i+n,false)],[(i,false),(i+n,true)]]

def agrees (n u v : Nat) : CNF Nat :=
  [[(u,false),(v+n,false)],[(u+n,false),(v,false)]]

def disagree (n u v : Nat) : CNF Nat :=
  [[(u,false),(v,false)],[(u+n,false),(v+n,false)]]

def ring (n : Nat) (uneven : Bool) : CNF Nat :=
  ((List.range (n-1)).flatMap fun i => agrees n i (i+1)) ++
    (if uneven then disagree n (n-1) 0 else agrees n (n-1) 0)

def fourClique : CNF Nat :=
  (List.range 4).flatMap fun u => ((List.range 4).filter (u < ·)).flatMap fun v => agrees 4 u v

/-- info: (some true, some false, none) -/
#guard_msgs in
#eval (decideDomains (build (ring 6 false)) (ringRows 6),
  decideDomains (build (ring 6 true)) (ringRows 6),decideDomains (build fourClique) (ringRows 4))

private theorem other_neighbor (i j : Fin 3) : ∃ k : Fin 3,k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- With three neighbors, an eliminated choice can enforce a genuine ternary requirement. -/
theorem three_neighbor_projection_not_binary :
    ¬ ∃ rel : Fin 3 → Fin 3 → Bool → Bool → Prop, ∀ a : Fin 3 → Bool,
      (∃ pick : Fin 3,∀ j,pick = j → a j = true) ↔ ∀ i j,rel i j (a i) (a j) := by
  rintro ⟨rel,exactOn⟩
  have allZero (i j : Fin 3) : rel i j false false := by
    obtain ⟨k,ki,kj⟩ := other_neighbor i j
    let a (v : Fin 3) := v == k
    have model : ∃ pick : Fin 3,∀ j,pick = j → a j = true :=
      ⟨k,fun j eq => by subst j; simp [a]⟩
    have ai : a i = false := beq_eq_false_iff_ne.mpr (Ne.symm ki)
    have aj : a j = false := beq_eq_false_iff_ne.mpr (Ne.symm kj)
    have allowed := (exactOn a).mp model i j
    rw [ai, aj] at allowed
    exact allowed
  obtain ⟨k,forced⟩ := (exactOn fun _ => false).mpr allZero
  exact Bool.false_ne_true (forced k rfl)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Controls
