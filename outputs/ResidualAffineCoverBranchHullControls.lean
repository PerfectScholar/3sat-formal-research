import ResidualAffineCoverBranchHullFeedbackNative

namespace CanonicalResidual.PhaseJoin.AffineCoverBranchHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials SAT)
open AffineClauseLearning (pin)

def target (n : Nat) (b : Bool) : Eqn := ⟨[n+3,n+4,n+5],b⟩

def switched (n : Nat) : Eqn := ⟨n :: (target n false).vars,true⟩

def gadget (n : Nat) : Denials :=
  [[pin (n,false),target n false],[switched n,target n false]]

def matched (polarity : Bool) : Query :=
  ([],gadget 0 ++ gadget 6 ++ gadget 12 ++ [[target 0 true,target 6 true,target 12 polarity]])

private theorem gadget_forces {n : Nat} {a : Nat → Bool}
    (safe : ∀ d ∈ gadget n, ¬ d.Holds a) : (target n true).Holds a := by
  have on : ¬ (target n false).Holds a := by
    intro denied
    cases choice : a n with
    | false =>
      apply safe [pin (n,false),target n false] (by simp [gadget])
      simp [AffineSystem.Holds,AffineClauseVolume.pin_holds,choice,denied]
    | true =>
      have switchedOn : (switched n).Holds a := by
        change (a n + ((target n false).vars.map a).sum) = true
        change ((target n false).vars.map a).sum = false at denied
        rw [choice,denied]
        rfl
      apply safe [switched n,target n false] (by simp [gadget])
      simp [AffineSystem.Holds,switchedOn,denied]
  exact (AffineWidthTwo.negate_exact (target n false) a).mpr on

theorem positive_sat : SAT (matched false) := by
  let a : Nat → Bool := fun v => [3,9,15].contains v
  have pass : (matched false).2.all (fun d => !(AffineRows.test d a)) = true := by decide +kernel
  refine ⟨a,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro d used holds
  have check := List.all_eq_true.mp pass d used
  rw [(AffineRows.test_exact d a).mpr holds] at check
  exact Bool.false_ne_true check

theorem negative_unsat : ¬ SAT (matched true) := by
  rintro ⟨a,_,safe⟩
  have one := gadget_forces (n := 0) (fun d hd => safe d (by simp [matched,hd]))
  have two := gadget_forces (n := 6) (fun d hd => safe d (by simp [matched,hd]))
  have three := gadget_forces (n := 12) (fun d hd => safe d (by simp [matched,hd]))
  exact safe [target 0 true,target 6 true,target 12 true] (by simp [matched])
    (by simp [AffineSystem.Holds,one,two,three])

def cube : Query :=
  ([],[false,true].flatMap fun b => [false,true].flatMap fun c =>
    [false,true].map fun d => [target 0 b,target 6 c,target 12 d])

theorem cube_unsat : ¬ SAT cube := by
  rintro ⟨a,_,safe⟩
  let b := ([3,4,5].map a).sum
  let c := ([9,10,11].map a).sum
  let d := ([15,16,17].map a).sum
  have member : [target 0 b,target 6 c,target 12 d] ∈ cube.2 := by
    have bits (x : Bool) : x ∈ [false,true] := by cases x <;> simp
    exact List.mem_flatMap.mpr ⟨b,bits b,List.mem_flatMap.mpr
      ⟨c,bits c,List.mem_map.mpr ⟨d,bits d,rfl⟩⟩⟩
  apply safe _ member
  change AffineSystem.Holds [target 0 b,target 6 c,target 12 d] a
  simp only [AffineSystem.Holds,List.forall_mem_cons]
  exact ⟨rfl,rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩

#print axioms positive_sat
#print axioms negative_unsat
#print axioms cube_unsat

end CanonicalResidual.PhaseJoin.AffineCoverBranchHull.Controls
