import SupportBlindNative
import ResidualContextualBinaryPivot

namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL

def Incident {V : Type} (v : V) (r : Clause V) : Prop := ∃ l ∈ r, l.1 = v

def Local {V : Type} (f : CNF V) (v : V) (a : V → Bool) : Prop :=
  ∀ r ∈ f, Incident v r → r.eval a = true

def Spare {V : Type} (f : CNF V) (v : V) (a : V → Bool) : Prop :=
  ∀ r ∈ f, Incident v r → ∃ l ∈ r, l.1 ≠ v ∧ a l.1 = l.2

def SpareAtEachName {V : Type} (f : CNF V) : Prop := ∀ v, ∃ a : V → Bool, Spare f v a

def LocalProjection {V : Type} [DecidableEq V] (f : CNF V) (v : V) (a : V → Bool) : Prop :=
  ∃ b : Bool, Local f v (Function.update a v b)

theorem incident_relabel {U V : Type} {fn : U → V} {u : U} {r : Clause U} (inj : Function.Injective fn) :
    Incident (fn u) (r.relabel fn) ↔ Incident u r := by
  constructor
  · rintro ⟨_,seen,same⟩
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp seen
    exact ⟨l,inside,inj same⟩
  · rintro ⟨l,seen,same⟩
    exact ⟨(fn l.1,l.2),List.mem_map_of_mem seen,congrArg fn same⟩

theorem local_rel {U V : Type} {fn : U → V} (inj : Function.Injective fn)
    (f : CNF U) (u : U) (a : V → Bool) : Local (f.relabel fn) (fn u) a ↔ Local f u (a ∘ fn) := by
  constructor
  · intro h r hr atU
    simpa only [Clause.eval_relabel] using h (r.relabel fn) (List.mem_map_of_mem hr)
      ((incident_relabel inj).mpr atU)
  · intro h r hr atV
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa only [Clause.eval_relabel] using h s hs ((incident_relabel inj).mp atV)

theorem spare_relabel {U V : Type} {f : CNF U} (h : SpareAtEachName f) {fn : U → V}
    (inj : Function.Injective fn) : SpareAtEachName (f.relabel fn) := by
  intro v
  classical
  by_cases inRange : ∃ u, fn u = v
  · obtain ⟨u,rfl⟩ := inRange
    obtain ⟨a,spare⟩ := h u
    let out := Function.extend fn a (fun _ => false)
    have values : out ∘ fn = a := Function.extend_comp inj _ _
    refine ⟨out,?_⟩
    intro r hr atV
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,away,hit⟩ := spare s hs ((incident_relabel inj).mp atV)
    exact ⟨(fn l.1,l.2),List.mem_map_of_mem hl,fun eq => away (inj eq),(congrFun values l.1).trans hit⟩
  · refine ⟨fun _ => false,?_⟩
    rintro r hr ⟨l,hl,same⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
    exact (inRange ⟨m.1,same⟩).elim

theorem localRows_exact (f : CNF Nat) (v : Nat) (a : Nat → Bool) :
    (BoundedPivot.localRows (f,v)).eval a = true ↔ Local f v a := by
  rw [CNF.eval_eq_true_iff]
  simp only [BoundedPivot.localRows,BoundedPivot.endpoints,PairProjection.localRows,List.mem_filter,
    PairProjection.touches,Bool.or_self,List.any_eq_true,beq_iff_eq,Local,Incident]
  exact ⟨fun h r hr touches => h r ⟨hr,touches⟩,fun h r hr => h r hr.1 hr.2⟩

theorem phases_local_projection {f : CNF Nat} {v : Nat} (width : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    (∃ g ∈ phases (f,v), g.eval a = true) ↔ LocalProjection f v a := by
  rw [phases_eval]
  have empty : frame (f,v) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by
    simp [short,width r (List.mem_filter.mp hr).1])
  simp only [empty,CNF.eval_nil,true_and,BoundedPivot.phase,CNF.eval_restrict,localRows_exact,LocalProjection]

end CanonicalResidual.ContextualBinaryPivot
