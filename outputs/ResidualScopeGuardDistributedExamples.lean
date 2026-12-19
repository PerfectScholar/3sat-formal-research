import ResidualScopeGuardDistributedNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed.Examples

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open GuardAnchorChain (Lit)

private def paired (l r : Lit) (v : Nat) : CNF Nat :=
  [[l,(v,false),r],[l,(v,true),r]]

def firstGroup : CNF Nat := paired (0,true) (1,true) 5 ++ paired (1,false) (2,true) 5
def secondGroup : CNF Nat := [(1,true),(3,true)] :: paired (2,false) (3,true) 6
def thirdGroup : CNF Nat := paired (3,false) (0,true) 7

def linked (base : CNF Nat) : Network := (base,[firstGroup,secondGroup,thirdGroup])

def positive : Network := linked []
def negative : Network := linked [[(0,false)]]

theorem linked_overlaps :
    (boundary positive firstGroup).length = 3 ∧
    (boundary positive secondGroup).length = 3 ∧
    (boundary positive thirdGroup).length = 2 ∧
    1 ∈ boundary positive firstGroup ∧ 1 ∈ boundary positive secondGroup ∧
    3 ∈ boundary positive secondGroup ∧ 3 ∈ boundary positive thirdGroup ∧
    0 ∈ boundary positive thirdGroup ∧ 0 ∈ boundary positive firstGroup := by decide +kernel

theorem linked_old_declines :
    CommonPivot.tryCommon (formula positive) = none ∧ CommonPivot.tryCommon (formula negative) = none := by decide +kernel

private def firstBinary : CNF Nat := [[(0,true),(1,true)],[(1,false),(2,true)]]
private def secondBinary : CNF Nat := [[(1,true),(3,true)],[(2,false),(3,true)]]
private def thirdBinary : CNF Nat := [[(3,false),(0,true)]]

private theorem paired_eval (l r : Lit) (v : Nat) (a : Nat → Bool) :
    (paired l r v).eval a = Clause.eval a [l,r] := by
  simp only [paired,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_true]
  cases p : a v <;> cases l.eval a <;> cases r.eval a <;> simp [Literal.eval,p]

private theorem first_value (a : Nat → Bool) : firstGroup.eval a = firstBinary.eval a := by
  simp only [firstGroup,CNF.eval_append,paired_eval,firstBinary,CNF.eval_cons,CNF.eval_nil,Bool.and_true]

private theorem second_value (a : Nat → Bool) : secondGroup.eval a = secondBinary.eval a := by
  simp only [secondGroup,CNF.eval_cons,paired_eval,secondBinary,CNF.eval_nil,Bool.and_true]

private theorem third_value (a : Nat → Bool) : thirdGroup.eval a = thirdBinary.eval a := by
  simp only [thirdGroup,paired_eval,thirdBinary,CNF.eval_cons,CNF.eval_nil,Bool.and_true]

private theorem represents {f g : CNF Nat} {names : List Nat}
    (same : ∀ a, f.eval a = g.eval a) (retained : g.vars ⊆ names) (a : Nat → Bool) :
    g.eval a = true ↔ Projects f names a := by
  constructor
  · intro sat
    exact ⟨a,(same a).trans sat,fun _ _ => rfl⟩
  · rintro ⟨w,sat,pins⟩
    have agreement : g.eval w = g.eval a := CNF.eval_congr (fun v hv => pins v (retained hv))
    exact agreement.symm.trans ((same w).symm.trans sat)

private theorem checked_binary {f : CNF Nat} (check : f.all LocalBinary.isBinary = true) :
    LocalBinary.Binary f := fun r used => of_decide_eq_true (List.all_eq_true.mp check r used)

private theorem first_hit (p : Network) (visible : firstBinary.vars ⊆ boundary p firstGroup) :
    (projectOne (firstGroup,boundary p firstGroup)).isSome = true :=
  projectOne_complete
    (show BatchBinary.shape (LocalBinary.start firstGroup) = true by decide +kernel)
    (Or.inr ⟨5,show CommonPivot.common (LocalBinary.start firstGroup).2 5 = true by decide +kernel⟩)
    (checked_binary (f := firstBinary) (by decide +kernel)) (represents first_value visible)

private theorem second_hit (p : Network) (visible : secondBinary.vars ⊆ boundary p secondGroup) :
    (projectOne (secondGroup,boundary p secondGroup)).isSome = true :=
  projectOne_complete
    (show BatchBinary.shape (LocalBinary.start secondGroup) = true by decide +kernel)
    (Or.inr ⟨6,show CommonPivot.common (LocalBinary.start secondGroup).2 6 = true by decide +kernel⟩)
    (checked_binary (f := secondBinary) (by decide +kernel)) (represents second_value visible)

private theorem third_hit (p : Network) (visible : thirdBinary.vars ⊆ boundary p thirdGroup) :
    (projectOne (thirdGroup,boundary p thirdGroup)).isSome = true :=
  projectOne_complete
    (show BatchBinary.shape (LocalBinary.start thirdGroup) = true by decide +kernel)
    (Or.inr ⟨7,show CommonPivot.common (LocalBinary.start thirdGroup).2 7 = true by decide +kernel⟩)
    (checked_binary (f := thirdBinary) (by decide +kernel)) (represents third_value visible)

private theorem linked_covered (p : Network) (which : p = positive ∨ p = negative) :
    ∃ b, solve p = some b := by
  have base : LocalBinary.Binary p.1 := by
    apply checked_binary
    rcases which with rfl | rfl <;> decide +kernel
  have coverage : (compile p).isSome = true := compile_complete base (by
    intro f found
    have groupList : p.2 = [firstGroup,secondGroup,thirdGroup] := by rcases which with rfl | rfl <;> rfl
    simp only [groupList,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl
    · apply first_hit
      rcases which with rfl | rfl <;> decide +kernel
    · apply second_hit
      rcases which with rfl | rfl <;> decide +kernel
    · apply third_hit
      rcases which with rfl | rfl <;> decide +kernel)
  cases built : compile p with
  | none => simp [built] at coverage
  | some g => exact ⟨TwoSAT.solve g,by simp [solve,built]⟩

private theorem linked_value (base : CNF Nat) (a : Nat → Bool) :
    (formula (linked base)).eval a = true ↔
      base.eval a = true ∧ firstBinary.eval a = true ∧ secondBinary.eval a = true ∧ thirdBinary.eval a = true := by
  change (base ++ (firstGroup ++ (secondGroup ++ (thirdGroup ++ []))) : CNF Nat).eval a = true ↔ _
  simp only [List.append_nil,CNF.eval_append,Bool.and_eq_true,first_value,second_value,third_value]

private theorem negative_unsat : ¬ (formula negative).Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨off,first,second,third⟩ := (linked_value [[(0,false)]] a).mp model
  cases p : a 0 <;> cases q : a 1 <;> cases s : a 2 <;> cases t : a 3 <;>
    simp [firstBinary,secondBinary,thirdBinary,CNF.eval_cons,Clause.eval_cons,Literal.eval,p,q,s,t] at off first second third

theorem linked_decided : solve positive = some true ∧ solve negative = some false := by
  constructor
  · obtain ⟨b,checked⟩ := linked_covered positive (Or.inl rfl)
    have model : (formula positive).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
    simpa only [(solve_exact checked).mpr model] using checked
  · obtain ⟨b,checked⟩ := linked_covered negative (Or.inr rfl)
    cases b
    · exact checked
    · exact (negative_unsat ((solve_exact checked).mp rfl)).elim

def exposedTriple : CNF Nat := [[(0,true),(1,true),(2,true)]]

def exposed : Network :=
  ([[(0,true),(0,false)],[(1,true),(1,false)],[(2,true),(2,false)]],[exposedTriple])

private def one (i : Nat) (v : Nat) : Bool := v == i

theorem exposed_no_binary_projection :
    ¬ ∃ g : CNF Nat, LocalBinary.Binary g ∧
      ∀ a, Projects g (boundary exposed exposedTriple) a ↔
        Projects exposedTriple (boundary exposed exposedTriple) a := by
  rintro ⟨g,binary,rep⟩
  have one0 : Projects g (boundary exposed exposedTriple) (one 0) :=
    (rep _).mpr ⟨one 0,by decide +kernel,fun _ _ => rfl⟩
  have one1 : Projects g (boundary exposed exposedTriple) (one 1) :=
    (rep _).mpr ⟨one 1,by decide +kernel,fun _ _ => rfl⟩
  have one2 : Projects g (boundary exposed exposedTriple) (one 2) :=
    (rep _).mpr ⟨one 2,by decide +kernel,fun _ _ => rfl⟩
  have collapsed := BinaryCoreSummary.projected_majority g (boundary exposed exposedTriple) binary _ _ _ one0 one1 one2
  let center (v : Nat) := BoundaryStates.majority (one 0 v) (one 1 v) (one 2 v)
  obtain ⟨w,sat,agree⟩ := (rep center).mp collapsed
  have off0 : w 0 = false := agree 0 (by decide +kernel)
  have off1 : w 1 = false := agree 1 (by decide +kernel)
  have off2 : w 2 = false := agree 2 (by decide +kernel)
  simp [exposedTriple,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,off0,off1,off2] at sat

theorem exposed_declines :
    (boundary exposed exposedTriple).length = 3 ∧ solve exposed = none := by
  refine ⟨by decide +kernel,?_⟩
  have impossible : projectOne (exposedTriple,boundary exposed exposedTriple) = none := by
    cases h : projectOne (exposedTriple,boundary exposed exposedTriple) with
    | none => rfl
    | some g =>
      obtain ⟨narrow,exactView⟩ := projectOne_sound h
      have stable (a : Nat → Bool) : Projects g (boundary exposed exposedTriple) a ↔ g.eval a = true := by
        constructor
        · rintro ⟨w,sat,same⟩
          have agrees : g.eval w = g.eval a := by
            apply CNF.eval_congr
            intro v hv
            obtain ⟨r,used,b,entry⟩ := CNF.mem_vars.mp hv
            exact same v ((narrow r used).2 (v,b) entry)
          exact agrees.symm.trans sat
        · exact fun sat => ⟨a,sat,fun _ _ => rfl⟩
      exact (exposed_no_binary_projection
        ⟨g,fun r hr => (narrow r hr).1,fun a => (stable a).trans (exactView a)⟩).elim
  have declined : reports exposed = [none] := by
    change [projectOne (exposedTriple,boundary exposed exposedTriple)] = [none]
    rw [impossible]
  simp [solve,compile,declined]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed.Examples
