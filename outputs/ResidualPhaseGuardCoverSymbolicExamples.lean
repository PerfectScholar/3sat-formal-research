import ResidualPhaseGuardCoverSymbolicPivot
import ResidualPhaseGuardCoverSymbolicNative

namespace CanonicalResidual.ProjectionWidth.GuardCover.Symbolic

open Cslib.Logic.PL

private def switchCut : Cut := [0,1]
private def switchBody : Clause Nat := [(2,true)]
private def switchSides : Unate.Phases :=
  ([[(0,true),(2,true)],[(1,true),(2,true)]],
   [[(0,false),(2,true)],[(1,false),(2,true)]])

private def firstGuard : Clause Nat := [(0,true),(1,false)]
private def secondGuard : Clause Nat := [(0,false),(1,true)]

theorem symbolic_detects_uncovered :
    hasMiss switchCut switchSides switchBody [firstGuard] = true := by decide

theorem symbolic_closes_cover :
    legalCheck switchCut switchSides switchBody firstGuard = true ∧
    legalCheck switchCut switchSides switchBody secondGuard = true ∧
    hasMiss switchCut switchSides switchBody [firstGuard,secondGuard] = false := by decide

private def resolvedSides : Unate.Phases :=
  ([[(0,true),(1,true)],[(0,false),(1,true)]],[[(1,true)]])

theorem symbolic_legal_via_implication :
    legalCheck [0,1] resolvedSides [] [(1,true)] = true ∧
      (selected [0,1] [] resolvedSides.1).all (fun c => !c.all ([(1,true)] : Clause Nat).contains) = true := by
  decide

private def ternarySides : Unate.Phases := ([[(0,true),(1,true)]],[[(1,true),(2,true)]])
private def off : Nat → Bool := fun _ => false
private def threeLits : Clause Nat := [(0,true),(1,true),(2,true)]

theorem ternarySides_only_empty_body {b : Context ([0,1,2] : Cut).toFinset} {r : Row}
    (need : r ∈ minimal (faces [0,1,2] ternarySides b)) : r = ∅ := by
  have options : bodyOptions [0,1,2] ternarySides = [[]] := by decide
  obtain ⟨c,hc,rfl⟩ := demanded_body_mem need
  rw [options] at hc
  obtain rfl := List.mem_singleton.mp hc
  rfl

theorem empty_body_has_ternary_summary :
    ∀ a : Nat → Bool, CNF.eval a [threeLits] = true ↔ Unate.model ternarySides a := by
  intro a
  simp only [threeLits,Unate.model,ternarySides,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,Bool.or_eq_true]
  tauto

theorem empty_body_requires_ternary {g : CNF Nat}
    (exactRep : ∀ a, g.eval a = true ↔ Unate.model ternarySides a) :
    ∃ c ∈ g, 3 ≤ c.length := by
  have reject : g.eval off = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have h := (empty_body_has_ternary_summary off).mpr ((exactRep off).mp yes)
    change false = true at h
    cases h
  obtain ⟨c,hc,bad⟩ := clause_false_iff.mp reject
  have forced (x : Nat) (used : (x,true) ∈ threeLits) : (x,true) ∈ c := by
    let repaired := Function.update off x true
    have fixed : repaired x = true := by simp [repaired]
    have good : CNF.eval repaired [threeLits] = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(x,true),used,fixed⟩
    have yes : g.eval repaired = true := (exactRep _).mpr ((empty_body_has_ternary_summary _).mp good)
    exact BinaryBasis.required_literal bad ((CNF.eval_eq_true_iff ..).mp yes c hc)
      (fun _ different => Function.update_of_ne different ..)
  have sub : threeLits ⊆ c := by
    intro l used
    rcases List.mem_cons.mp used with h | rest
    · subst l
      exact forced 0 (by decide)
    · rcases List.mem_cons.mp rest with h | last
      · subst l
        exact forced 1 (by decide)
      · obtain rfl := List.mem_singleton.mp last
        exact forced 2 (by decide)
  exact ⟨c,hc,(show threeLits.Nodup by decide).length_le_of_subset sub⟩

end CanonicalResidual.ProjectionWidth.GuardCover.Symbolic
