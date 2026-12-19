import ResidualPhaseChoiceTwoSupport

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport.Barrier

open Cslib.Logic.PL

set_option maxHeartbeats 6500000
set_option maxRecDepth 14500

private def colors : List Nat := [0,1,2]
private def nodes : List Nat := [0,1,2,3,4]
private def domain (i : Nat) : Domain := (colors.map (·,true),i)
private def crossing (i j c : Nat) : Nat :=
  if (i == 1 && j == 3) || (i == 2 && (j == 3 || j == 4)) then
    if c == 0 then 1 else if c == 1 then 0 else c
  else c

private def constraint (i j x y : Nat) : Bool :=
  if i < j then y != crossing i j x
  else if j < i then x != crossing j i y
  else true

def shiftedClique : State :=
  let ds := nodes.map domain
  let cs := options ds
  (ds,cs.flatMap fun a =>
    (cs.filter fun b => constraint a.1 b.1 a.2.1 b.2.1).map (a,·))

theorem all_distinct_arcs_have_two_supports :
    shiftedClique.1.all (fun p => shiftedClique.1.all (fun r => (p.2 == r.2) ||
      p.1.all (fun a => decide ((pool shiftedClique.2 r (offer p a)).length = 2)))) = true := by
  decide +kernel

theorem no_uniform_arc : TwoSupport.pick shiftedClique = none := by
  decide +kernel

private theorem functional_none : FunctionalContract.pick shiftedClique = none := by decide +kernel
private theorem low_degree_none : ChoicePair.pick shiftedClique = none := by decide +kernel
private theorem domains_nonempty : emptyDomain shiftedClique = false := by decide +kernel

theorem declines : decideResidual (TwoSupport.sweep shiftedClique) = none := by
  have stable : TwoSupport.advance shiftedClique = shiftedClique := by
    simp [TwoSupport.advance,FunctionalContract.advance,ChoicePair.advance,
      no_uniform_arc,functional_none,low_degree_none,domains_nonempty]
  have fixed (n : Nat) : TwoSupport.advance^[n] shiftedClique = shiftedClique := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,stable]
  unfold TwoSupport.sweep
  rw [fixed]
  rfl

private def vectors : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => colors.flatMap fun c => (vectors n).map (c :: ·)

private theorem vector_mem (xs : List Nat) (fit : ∀ c ∈ xs, c ∈ colors) :
    xs ∈ vectors xs.length := by
  induction xs with
  | nil => exact List.mem_singleton.mpr rfl
  | cons c cs ih =>
    exact List.mem_flatMap.mpr ⟨c,fit c List.mem_cons_self,List.mem_map_of_mem
      (ih (fun c h => fit c (List.mem_cons_of_mem _ h)))⟩

private def valid (xs : List Nat) : Bool :=
  nodes.all fun i => nodes.all fun j => constraint i j (xs[i]?.getD 0) (xs[j]?.getD 0)

private theorem finite_obstruction : (vectors 5).all (fun xs => !valid xs) = true := by
  decide +kernel

private theorem constraint_of_allowed {a b : Choice} (ok : allowed shiftedClique.2 a b = true) :
    constraint a.1 b.1 a.2.1 b.2.1 = true := by
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a',_,used⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp first)
  obtain ⟨b',listed,eq⟩ := List.mem_map.mp used
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact (List.mem_filter.mp listed).2

theorem unsatisfiable : ¬ Model shiftedClique := by
  rintro ⟨w,domains,links⟩
  have used {i : Nat} (hi : i ∈ nodes) : domain i ∈ shiftedClique.1 := List.mem_map_of_mem hi
  have value (i : Nat) (hi : i ∈ nodes) : (w i).1 ∈ colors := by
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (domains _ (used hi))
    exact congrArg Prod.fst eq ▸ hk
  let xs := nodes.map fun i => (w i).1
  have listed : xs ∈ vectors 5 :=
    vector_mem xs (fun c hc => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      exact value i hi)
  have atI (i : Nat) (hi : i ∈ nodes) : xs[i]?.getD 0 = (w i).1 := by
    have loc : nodes[i]? = some i := by
      simp [nodes] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [xs,List.getElem?_map,loc]
  have satisfies : valid xs = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    rw [atI i hi,atI j hj]
    by_cases eq : i = j
    · subst j
      simp [constraint]
    · exact constraint_of_allowed (links (domain i) (used hi) (domain j) (used hj) eq)
  have misses := List.all_eq_true.mp finite_obstruction xs listed
  simp [satisfies] at misses

end CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport.Barrier
