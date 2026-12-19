import ResidualPhaseRelativeBorderPortChainExchangeTrace
import ResidualPhaseRelativeBorderPortChainTables
import ResidualPhaseRelativeBorderPortChainPointed

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open ParityLift (constantThree constantThree_no_exchange)

def Boundary {I : Type} (f : Instance) (ports : I ↪ Nat) : Set (I → Bool) :=
  {x | ∃ a : Nat → Bool, f.eval Table.sem a=true ∧ ∀ i, a (ports i)=x i}

private theorem once_present {f : Instance} {v : Nat} (once : f.vars.count v=1) : v∈f.vars :=
  List.count_pos_iff.mp (by rw [once]; decide)

private noncomputable def portOccurrence {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (i : I) : CSP.Occurrence f :=
  ((exists_occurrence_iff (F := f) (ports i)).mpr (once_present (once i))).choose

private theorem portOccurrence_var {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (i : I) :
    (portOccurrence f ports once i).var=ports i :=
  ((exists_occurrence_iff (F := f) (ports i)).mpr (once_present (once i))).choose_spec

noncomputable def visible {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) : I ↪ Loose f where
  toFun i := ⟨portOccurrence f ports once i,by
    rintro ⟨p,e⟩
    have name := congrArg CSP.Occurrence.var e
    rw [pairedEnd_var,portOccurrence_var] at name
    have count := once i
    rw [← name,p.1.property] at count
    omega⟩
  inj' := by
    intro i j eq
    apply ports.injective
    have name := congrArg (fun r : Loose f => r.val.var) eq
    exact (portOccurrence_var f ports once i).symm.trans (name.trans (portOccurrence_var f ports once j))

@[simp] theorem visible_var {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (i : I) : (visible f ports once i).val.var=ports i :=
  portOccurrence_var f ports once i

noncomputable def visibleFirst {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) : I ⊕ Outside (visible f ports once) ≃ Loose f :=
  (Equiv.sumComm _ _).trans (splitRange (visible f ports once))

@[simp] theorem visibleFirst_left {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (i : I) :
    visibleFirst f ports once (.inl i)=visible f ports once i := rfl

@[simp] theorem visibleFirst_right {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (r : Outside (visible f ports once)) :
    visibleFirst f ports once (.inr r)=r.val := rfl

def beforeProject {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) : Set ((I ⊕ Outside (visible f ports once)) → Bool) :=
  {z | (fun o => z ((visibleFirst f ports once).symm o))∈trace (beforeTrace f)}

theorem boundary_eq_project {I : Type} (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (cap : ∀ v, f.vars.count v≤2) :
    Boundary f ports=ParityLift.project (beforeProject f ports once) := by
  ext x
  constructor
  · rintro ⟨a,model,phase⟩
    refine ⟨fun r => a r.val.val.var,(trace_exact f cap _).mpr ⟨a,model,?_⟩⟩
    intro r
    obtain ⟨part,rfl⟩ := (visibleFirst f ports once).surjective r
    rw [Equiv.symm_apply_apply]
    cases part with
    | inl i => simpa using phase i
    | inr r => simp
  · rintro ⟨y,witness⟩
    obtain ⟨a,model,phase⟩ := (trace_exact f cap _).mp witness
    refine ⟨a,model,fun i => ?_⟩
    have visibleAt : (visibleFirst f ports once).symm (visible f ports once i)=.inl i :=
      (visibleFirst f ports once).symm_apply_eq.mpr (visibleFirst_left f ports once i).symm
    simpa [visibleAt] using phase (visible f ports once i)

theorem boundary_exchange {I : Type} [DecidableEq I] (f : Instance) (ports : I ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (cap : ∀ v, f.vars.count v≤2)
    (exchange : ∀ c∈f, IsDeltaMatroid (Allowed c)) (present : (Boundary f ports).Nonempty) :
    IsDeltaMatroid (Boundary f ports) := by
  classical
  rw [boundary_eq_project f ports once cap] at present ⊢
  obtain ⟨x,y,ready⟩ := present
  have before : (trace (beforeTrace f)).Nonempty := ⟨_,ready⟩
  have combined := (beforeTrace_exchange f exchange).trace before
  exact ParityLift.project_exchange (combined.reindex (visibleFirst f ports once).symm)

theorem no_copy_gadget (f : Instance) (ports : Fin 3 ↪ Nat)
    (once : ∀ i, f.vars.count (ports i)=1) (cap : ∀ v, f.vars.count v≤2)
    (exchange : ∀ c∈f, IsDeltaMatroid (Allowed c)) : Boundary f ports≠constantThree := by
  intro same
  have present : (Boundary f ports).Nonempty := by
    rw [same]
    exact ⟨fun _ => false,by simp [constantThree]⟩
  exact constantThree_no_exchange (same ▸ boundary_exchange f ports once cap exchange present)

theorem exact_copy_uses_ports (f : Instance) (ports : Fin 3 ↪ Nat)
    (correct : Boundary f ports=constantThree) (i : Fin 3) : ports i∈f.vars := by
  by_contra absent
  have zero : (fun _ => false)∈Boundary f ports := by rw [correct]; simp [constantThree]
  obtain ⟨a,model,pins⟩ := zero
  let adjusted := Function.update a (ports i) true
  have same : ∀ v∈f.vars, adjusted v=a v := by
    intro v used
    have different : v≠ports i := by
      intro eq
      subst v
      exact absent used
    exact Function.update_of_ne different _ _
  let x : Fin 3 → Bool := adjusted ∘ ports
  have projected : x∈Boundary f ports :=
    ⟨adjusted,(CSP.eval_congr same).trans model,fun _ => rfl⟩
  have atI : x i=true := by simp [x,adjusted]
  let j : Fin 3 := if i=0 then 1 else 0
  have different : j≠i := by
    by_cases h : i=0 <;> simp [j,h,Ne.symm]
  have atJ : x j=false := by
    change Function.update a (ports i) true (ports j)=false
    rw [Function.update_of_ne (fun eq => different (ports.injective eq))]
    exact pins j
  rw [correct] at projected
  simp only [constantThree,Set.mem_insert_iff,Set.mem_singleton_iff] at projected
  rcases projected with allFalse | allTrue
  · have eq := congrFun allFalse i
    simp [atI] at eq
  · have eq := congrFun allTrue j
    simp [atJ] at eq

theorem copy_requires_extra_use (f : Instance) (ports : Fin 3 ↪ Nat)
    (correct : Boundary f ports=constantThree) (exchange : ∀ c∈f, IsDeltaMatroid (Allowed c)) :
    (∃ v, 3≤f.vars.count v) ∨ ∃ i, 2≤f.vars.count (ports i) := by
  by_contra fail
  push Not at fail
  have cap : ∀ v, f.vars.count v≤2 := fun v => by have h := fail.1 v; omega
  have once : ∀ i, f.vars.count (ports i)=1 := fun i => by
    have pos := List.count_pos_iff.mpr (exact_copy_uses_ports f ports correct i)
    have bound := fail.2 i
    omega
  exact no_copy_gadget f ports once cap exchange correct

theorem attached_copy_requires_three (gadget host : Instance) (ports : Fin 3 ↪ Nat)
    (correct : Boundary gadget ports=constantThree)
    (exchange : ∀ c∈gadget, IsDeltaMatroid (Allowed c))
    (attached : ∀ i, ports i∈host.vars) :
    ∃ v, 3≤(gadget++host : Instance).vars.count v := by
  have add (v : Nat) :
      (gadget++host : Instance).vars.count v=gadget.vars.count v+host.vars.count v := by
    simp [CSP.vars,List.flatMap_append,List.count_append]
  rcases copy_requires_extra_use gadget ports correct exchange with ⟨v,large⟩ | ⟨i,twice⟩
  · exact ⟨v,by rw [add]; omega⟩
  · have hostUse := List.count_pos_iff.mpr (attached i)
    exact ⟨ports i,by rw [add]; omega⟩

theorem boundary_tables {I : Type} (net : Network) (ports : I ↪ Nat)
    (width : ∀ gs∈net, (scope gs).length≤3) :
    Boundary (tables net) ports={x | Pointed.Projection net ports x} := by
  ext x
  apply exists_congr
  intro a
  apply and_congr_left'
  simp only [CSP.eval,List.all_eq_true,tables,List.forall_mem_map]
  exact forall₂_congr fun gs hg => table_exact (width gs hg) a

theorem sparse_copy_requires_repeated_port (net : Network) (ports : Fin 3 ↪ Nat)
    (valid : Valid net) (exchange : ∀ gs∈net, IsDeltaMatroid (Allowed (table gs)))
    (correct : {x | Pointed.Projection net ports x}=constantThree) :
    ∃ i, exteriorUse net (ports i)=2 := by
  have width : ∀ gs∈net, (scope gs).length≤3 := fun gs hg => by
    rw [scope_length]
    exact (valid.1 gs hg).2.1
  have tableCorrect := (boundary_tables net ports width).trans correct
  have edgeLocal : ∀ c∈tables net, IsDeltaMatroid (Allowed c) := by
    simp only [tables,List.forall_mem_map]
    exact exchange
  rcases copy_requires_extra_use (tables net) ports tableCorrect edgeLocal with ⟨v,large⟩ | ⟨i,twice⟩
  · rw [tables_count] at large
    have cap := valid.2 v
    omega
  · rw [tables_count] at twice
    exact ⟨i,Nat.le_antisymm (valid.2 _) twice⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface
