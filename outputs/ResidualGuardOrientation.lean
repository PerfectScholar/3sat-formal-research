import ResidualGuardDiscovery

/-! Positive-incidence locality can disappear when literals are reoriented. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib.Logic.PL

def PositivelyConnected (f : CNF Nat) : Prop :=
  ∀ u ∈ f.vars, ∀ v ∈ f.vars, Relation.ReflTransGen (fun p q => adjacent f p q = true) u v

private theorem along_path {f : CNF Nat} {names : List Nat} (cl : closed f names = true) {u v : Nat}
    (path : Relation.ReflTransGen (fun p q => adjacent f p q = true) u v) (start : u ∈ names) :
    v ∈ names := by
  induction path with
  | refl => exact start
  | @tail a b _ edge ih =>
    obtain ⟨r,hr,pos,⟨p,hp,pa⟩,⟨q,hq,qb⟩⟩ := (adjacent_iff f a b).mp edge
    have h := (closed_iff f names).mp cl r hr pos ⟨p,hp,pa.symm ▸ ih⟩ q hq
    exact qb ▸ h

theorem fixed_of_connected_no_hub {f : CNF Nat} (connected : PositivelyConnected f)
    (noHub : ∀ h ∈ f.vars, ∃ v ∈ f.vars, adjacent f h v = false) : step f = f := by
  have empty : marked f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨p,hp,atW⟩ := List.mem_flatMap.mp hw
    obtain ⟨h,hh,b,names,_⟩ := plan_mem.mp hp
    have eq : p.1 = neighborhood f h := congrArg Prod.fst names
    have live := CNF.mem_distinctVars.mp hh
    have cl := plan_closed hp
    rw [eq] at cl atW
    have wLive := CNF.mem_distinctVars.mp (List.mem_filter.mp atW).1
    obtain ⟨v,hv,miss⟩ := noHub h live
    have captures := along_path cl (connected w wLive v hv) atW
    rw [neighborhood_iff.mp captures] at miss
    contradiction
  unfold step
  split
  · rw [empty]
    apply List.filter_eq_self.mpr
    intro r _
    simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
      List.toFinset_nil,Finset.notMem_empty,and_false,exists_false,not_false_eq_true]
  · rfl

def orientationExample : CNF Nat := [
  [(0,false),(1,false),(2,true)], [(3,false),(4,false),(5,true)],
  [(2,false),(3,false),(4,false)], [(5,false),(0,false),(1,false)]
]

theorem orientation_matters :
    step orientationExample = [] ∧
    step (PolarityChange.formula (fun _ => true) orientationExample) =
      PolarityChange.formula (fun _ => true) orientationExample ∧
    ((PolarityChange.formula (fun _ => true) orientationExample).Satisfiable ↔ orientationExample.Satisfiable) := by
  refine ⟨?_,?_,PolarityChange.formula_sat ..⟩
  · decide
  · decide

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.fixed_of_connected_no_hub
#print axioms CanonicalResidual.GuardDiscovery.orientation_matters
