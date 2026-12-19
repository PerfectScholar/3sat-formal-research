import ResidualSharedXORBinaryFeedbackSchedule

/-! A single clause on three independent names gives the learner no short consequences. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback

open Cslib.Logic.PL ProjectionWidth
open BinaryCover (Wide)
open ConsequenceClosure (mem_shortWords)
open PrivateXORProjection (Loads)

def singletons (x y z : Literal Nat) : Loads := ([x],[y],[z])

private theorem spare {x y z : Literal Nat} (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1)
    {r : Clause Nat} (short : r.length ≤ 2) : ∃ l ∈ [x,y,z], l.1 ∉ r.map Prod.fst := by
  by_contra! full
  have nodup : ([x.1,y.1,z.1] : List Nat).Nodup := by simp [xy,xz,yz]
  have contained : [x.1,y.1,z.1] ⊆ r.map Prod.fst := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact full x (by simp)
    · exact full y (by simp)
    · exact full z (by simp)
  have impossible := nodup.length_le_of_subset contained
  simp only [List.length_cons,List.length_nil,List.length_map] at impossible
  omega

theorem singleton_short_trivial {x y z : Literal Nat}
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1)
    {r : Clause Nat} (short : r.length ≤ 2)
    (consequence : ∀ a, PrivateXORProjection.factor (singletons x y z) a = true → r.eval a = true)
    (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨l,used,outside⟩ := spare xy xz yz short
  let b := Function.update a l.1 l.2
  have same : CNF.eval b [r] = CNF.eval a [r] := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,sign,hLit⟩ := CNF.mem_vars.mp hv
    obtain rfl := List.mem_singleton.mp hc
    have diff : v ≠ l.1 := fun eq => outside (eq ▸ List.mem_map_of_mem hLit)
    exact Function.update_of_ne diff _ _
  have agrees : r.eval b = r.eval a := by simpa only [CNF.eval_cons,CNF.eval_nil,Bool.and_true] using same
  have trueL : l.eval b = true := (Literal.eval_eq_true_iff ..).mpr (Function.update_self _ _ _)
  have offered : [l] ∈ terms (singletons x y z) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [singletons,terms]
  have factor : PrivateXORProjection.factor (singletons x y z) b = true :=
    (factor_true _ _).mpr ⟨[l],offered,fun l' h => (List.mem_singleton.mp h).symm ▸ trueL⟩
  exact agrees.symm ▸ consequence b factor

def DistinctSingletons (f : Loads) : Prop :=
  ∃ x y z : Literal Nat, x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 ∧ f = singletons x y z

theorem singletons_fixed {fs : List Loads} (all : ∀ f ∈ fs, DistinctSingletons f) :
    let s : State := (([],[]),fs)
    learned s = seed s := by
  let s : State := (([],[]),fs)
  change learned s = seed s
  have wb : Wide ([] : CNF Nat) := fun _ h => (List.not_mem_nil h).elim
  have stopped : first s (seed s) = none := by
    apply List.find?_eq_none.mpr
    intro r listed
    intro yes
    obtain ⟨f,hf,proved⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
    have wanted : r ∈ seed s := by
      apply (summary_mem wb).mpr
      refine ⟨listed,?_⟩
      have localEntailment := (test_exact wb (fun t ht => BinaryCover.alphabet_scope hf ht)
        (mem_shortWords.mp listed).2).mp proved
      obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := all f hf
      exact fun a _ => singleton_short_trivial xy xz yz (catalog_width listed)
        (fun u h => localEntailment u rfl h) a
    have miss := (Bool.and_eq_true_iff.mp yes).1
    rw [List.contains_iff_mem.mpr wanted] at miss
    exact Bool.false_ne_true miss
  have stable : next s (seed s) = seed s := by simp only [next,step,stopped]
  exact Function.iterate_fixed stable _

namespace Barrier

private def signPair (x y z : Bool) : Loads := singletons (0,x) (1,y) (2,z)

def cube : State := (([],[]),[false,true].flatMap fun x =>
  [false,true].flatMap fun y => [false,true].map (signPair x y))

private theorem cube_mem (x y z : Bool) : signPair x y z ∈ cube.2 := by
  exact List.mem_flatMap.mpr ⟨x,by cases x <;> simp,
    List.mem_flatMap.mpr ⟨y,by cases y <;> simp,List.mem_map_of_mem (by cases z <;> simp)⟩⟩

theorem cube_quiet : learned cube = seed cube := by
  apply singletons_fixed
  intro f used
  obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rest'⟩ := List.mem_flatMap.mp rest
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp rest'
  exact ⟨(0,x),(1,y),(2,z),by simp,by simp,by simp,rfl⟩

theorem cube_unsat : ¬ Satisfiable cube := by
  rintro ⟨a,model⟩
  have fails := model.2 _ (cube_mem (!a 0) (!a 1) (!a 2))
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [signPair,singletons,PrivateXORProjection.factor,Literal.eval,h₀,h₁,h₂] at fails

end Barrier
end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback
