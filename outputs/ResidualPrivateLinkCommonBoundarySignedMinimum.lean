import ResidualPrivateLinkCommonBoundaryMinimum
import Mathlib.Logic.Equiv.Fintype

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum

open Cslib.Logic.PL
open Controls (wideFamily)
open WideAuxiliary (ExtendsBy)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1500000

def signedFamily (n : Nat) (label : Nat → Literal Nat) : CNF Nat :=
  (wideFamily n).map (List.map fun l => label l.1)

private def image (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) : CNF Nat :=
  (PolarityChange.formula mask f).relabel p

private def pull (p : Equiv.Perm Nat) (mask : Nat → Bool) (a : Nat → Bool) : Nat → Bool :=
  PolarityChange.assignment mask (a ∘ p)

private def push (p : Equiv.Perm Nat) (mask : Nat → Bool) (a : Nat → Bool) : Nat → Bool :=
  PolarityChange.assignment mask a ∘ p.symm

private theorem pull_push (p : Equiv.Perm Nat) (mask : Nat → Bool) (a : Nat → Bool) :
    pull p mask (push p mask a) = a := by
  unfold pull push
  rw [show (PolarityChange.assignment mask a ∘ p.symm) ∘ p = PolarityChange.assignment mask a from
    funext (fun v => by simp [Function.comp_apply])]
  exact PolarityChange.assignment_inverse mask a

private theorem push_pull (p : Equiv.Perm Nat) (mask : Nat → Bool) (a : Nat → Bool) :
    push p mask (pull p mask a) = a := by
  unfold push pull
  rw [PolarityChange.assignment_inverse]
  funext v
  simp [Function.comp_apply]

private theorem image_eval (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) (a : Nat → Bool) :
    (image p mask f).eval a = f.eval (pull p mask a) := by
  rw [image,CNF.eval_relabel,PolarityChange.formula_eval]
  rfl

private theorem relabel_aux (p : Equiv.Perm Nat) (aux : Finset Nat) (v : Nat) :
    p v ∈ aux.map p.toEmbedding ↔ v ∈ aux := by
  simp

private theorem image_extends (p : Equiv.Perm Nat) (mask : Nat → Bool)
    (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) :
    ExtendsBy (image p mask f) (aux.map p.toEmbedding) a ↔ ExtendsBy f aux (pull p mask a) := by
  constructor
  · rintro ⟨b,kept,bModel⟩
    refine ⟨pull p mask b,?_ ,(image_eval ..).symm ▸ bModel⟩
    intro v hv
    have same := kept (p v) (fun hit => hv ((relabel_aux p aux v).mp hit))
    simp only [pull,PolarityChange.assignment,Function.comp_apply,same]
  · rintro ⟨b,kept,bModel⟩
    refine ⟨push p mask b,?_,?_⟩
    · intro y hy
      have visible : p.symm y ∉ aux := by
        intro used
        exact hy (by simpa using (relabel_aux p aux (p.symm y)).mpr used)
      have same := kept (p.symm y) visible
      change PolarityChange.assignment mask b (p.symm y) = a y
      unfold PolarityChange.assignment
      rw [same]
      exact congrFun (push_pull p mask a) y
    · rw [image_eval,pull_push]
      exact bModel

private theorem image_represents {f g : CNF Nat} {aux : Finset Nat} (p : Equiv.Perm Nat) (mask : Nat → Bool) :
    Represents (image p mask f) (aux.map p.toEmbedding) (image p mask g) ↔ Represents f aux g := by
  unfold Represents
  simp only [image_extends,image_eval]
  constructor
  · intro h a
    simpa only [pull_push] using h (push p mask a)
  · intro h a
    exact h (pull p mask a)

private theorem image_size (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) :
    (image p mask f).length = f.length := by
  simp [image,CNF.relabel,PolarityChange.formula]

private theorem image_width (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) :
    (∀ r ∈ image p mask f, r.length ≤ 3) ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [image,CNF.relabel,PolarityChange.formula,PolarityChange.row]

private theorem image_vars (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) :
    (image p mask f).vars = f.vars.map p := by
  rw [image,CNF.vars_relabel,PolarityChange.vars_formula]

private theorem cancel_formula (p : Equiv.Perm Nat) (mask : Nat → Bool) (f : CNF Nat) :
    image p mask (PolarityChange.formula mask (f.relabel p.symm)) = f := by
  rw [image,PolarityChange.formula_inverse]
  have rowCancel (r : Clause Nat) : (r.relabel p.symm).relabel p = r := by
    simp [Clause.relabel,List.map_map,Function.comp_def,Prod.map]
  simp only [CNF.relabel,List.map_map,Function.comp_def,rowCancel,List.map_id']

private theorem cancel_aux (p : Equiv.Perm Nat) (aux : Finset Nat) :
    (aux.map p.symm.toEmbedding).map p.toEmbedding = aux := by
  ext y
  have inside := (relabel_aux p (aux.map p.symm.toEmbedding) (p.symm y))
  simpa only [Equiv.apply_symm_apply,relabel_aux] using inside

private theorem canonical_lit {n : Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ wideFamily n) (hl : l ∈ r) : l.1 < 2*n+2 ∧ l.2 = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have bound := List.mem_range.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> exact ⟨by omega,rfl⟩

theorem signedFamily_image {n : Nat} {label : Nat → Literal Nat}
    (distinct : Set.InjOn (fun v => (label v).1) (Set.Iio (2*n+2))) :
    ∃ (p : Equiv.Perm Nat) (mask : Nat → Bool), signedFamily n label = image p mask (wideFamily n) := by
  let names (v : Fin (2*n+2)) := (label v.val).1
  have inj : Function.Injective names := by
    intro v w same
    exact Fin.ext (distinct v.isLt w.isLt same)
  obtain ⟨p,on⟩ := Equiv.Perm.exists_extending_pair Fin.val names Fin.val_injective inj
  let mask (v : Nat) := !(label v).2
  refine ⟨p,mask,?_⟩
  simp only [signedFamily,image,CNF.relabel,PolarityChange.formula,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r hr
  simp only [PolarityChange.row,Clause.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro l hl
  obtain ⟨bound,sign⟩ := canonical_lit hr hl
  apply Prod.ext
  · exact (on ⟨l.1,bound⟩).symm
  · change (label l.1).2 = signedValue l.2 (!(label l.1).2)
    rw [sign]
    cases (label l.1).2 <;> rfl

theorem signed_clause_and_auxiliary_lower {n : Nat} {label : Nat → Literal Nat}
    (positive : 0 < n) (distinct : Set.InjOn (fun v => (label v).1) (Set.Iio (2*n+2)))
    {f : CNF Nat} {aux : Finset Nat} (exact : Represents f aux (signedFamily n label))
    (width : ∀ r ∈ f, r.length ≤ 3) : n+1 ≤ f.length ∧ ∃ v ∈ aux, v ∈ f.vars := by
  obtain ⟨p,mask,family⟩ := signedFamily_image distinct
  let original := PolarityChange.formula mask (f.relabel p.symm)
  let earlier := aux.map p.symm.toEmbedding
  have back : image p mask original = f := cancel_formula p mask f
  have backNames : earlier.map p.toEmbedding = aux := cancel_aux p aux
  have before : Represents original earlier (wideFamily n) :=
    (image_represents p mask).mp (by simpa only [back,backNames,← family] using exact)
  have bounded : ∀ r ∈ original, r.length ≤ 3 :=
    (image_width p mask original).mp (by simpa only [back] using width)
  have size := (image_size p mask original)
  rw [back] at size
  refine ⟨size.symm ▸ clause_lower positive bounded before,?_⟩
  obtain ⟨v,inside,appears⟩ := auxiliary_lower positive bounded before
  have goes : p v ∈ f.vars := by
    rw [← back,image_vars]
    exact List.mem_map_of_mem appears
  exact ⟨p v,backNames ▸ (relabel_aux p earlier v).mpr inside,goes⟩

theorem signed_minimum_attained {n : Nat} {label : Nat → Literal Nat}
    (distinct : Set.InjOn (fun v => (label v).1) (Set.Iio (2*n+2))) :
    ∃ f : CNF Nat, ∃ aux : Finset Nat, Represents f aux (signedFamily n label) ∧
      (∀ r ∈ f, r.length ≤ 3) ∧ f.length = n+1 ∧ aux.card = 1 := by
  obtain ⟨p,mask,family⟩ := signedFamily_image distinct
  refine ⟨image p mask (witness n),({2*n+2} : Finset Nat).map p.toEmbedding,?_,?_,?_,?_⟩
  · rw [family]
    exact (image_represents p mask).mpr (witness_exact n)
  · exact (image_width p mask (witness n)).mpr (witness_size n).2
  · exact (image_size p mask (witness n)).trans (witness_size n).1
  · simp

/-- The actual shared-boundary constructor attains the lower bound when the
selected group consists of all the disjoint binary tails. -/
theorem factored_attains_signed_minimum {n : Nat} {label : Nat → Literal Nat} {x : Nat}
    (positive : 0 < n) (distinct : Set.InjOn (fun v => (label v).1) (Set.Iio (2*n+2)))
    (fresh : x ∉ (signedFamily n label).vars) :
    let f := signedFamily n label
    let key : Key := (label 0,label 1)
    let g := factored x f key
    Represents g {x} f ∧ (∀ r ∈ g, r.length ≤ 3) ∧ g.length = n+1 := by
  let f := signedFamily n label
  let key : Key := (label 0,label 1)
  let g := factored x f key
  have rows : f.length = n := by simp [f,signedFamily,wideFamily]
  have apart : key.1.1 ≠ key.2.1 := fun same =>
    Nat.zero_ne_one (distinct (by change 0 < 2*n+2; omega) (by change 1 < 2*n+2; omega) same)
  have shape (r : Clause Nat) (used : r ∈ f) :
      r.length = 4 ∧ key.1 ∈ r ∧ key.2 ∈ r ∧ r.Nodup := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    have unique : s.Nodup := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      simp
    have width : s.length = 4 ∧ (0,true) ∈ s ∧ (1,true) ∈ s := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      simp
    refine ⟨by simp [width.1],List.mem_map_of_mem width.2.1,List.mem_map_of_mem width.2.2,?_⟩
    apply List.Nodup.map_on _ unique
    intro u hu v hv same
    obtain ⟨uBound,uSign⟩ := canonical_lit hs hu
    obtain ⟨vBound,vSign⟩ := canonical_lit hs hv
    exact Prod.ext (distinct uBound vBound (congrArg Prod.fst same)) (uSign.trans vSign.symm)
  have selected : group f key = f := List.filter_eq_self.mpr (fun r hr => by
    obtain ⟨size,first,second,_⟩ := shape r hr
    simp [covers,size,first,second])
  have many : group f key ≠ [] := by
    rw [selected,← List.length_pos_iff,rows]
    exact positive
  have demand_eq (cs : CNF Nat) (size : ∀ r ∈ cs, r.length = 4) :
      BatchPacking.demand cs = cs.length := by
    induction cs with
    | nil => rfl
    | cons r rs ih =>
      rw [BatchPacking.demand_cons,ih (fun q hq => size q (List.mem_cons_of_mem _ hq))]
      simp [BatchPacking.need,size r List.mem_cons_self,Nat.add_comm]
  have count := factor_demand x f key apart (fun r hr => (shape r hr).2.2.2)
  rw [selected,demand_eq f (fun r hr => (shape r hr).1)] at count
  have zero : BatchPacking.demand g = 0 := by
    change BatchPacking.demand g + f.length = f.length at count
    omega
  refine ⟨factor_extends fresh many apart (fun r hr => (shape r hr).2.2.2),?_,?_⟩
  · intro r hr
    have none : (g.flatMap fun r => r.drop 3) = [] := List.length_eq_zero_iff.mp zero
    have tail : r.drop 3 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      have included := List.mem_flatMap.mpr ⟨r,hr,hl⟩
      rw [none] at included
      exact List.not_mem_nil included
    have length := congrArg List.length tail
    simp only [List.length_drop,List.length_nil] at length
    omega
  · exact (factor_count x f key).trans (congrArg (· + 1) rows)

#print axioms signedFamily_image
#print axioms signed_clause_and_auxiliary_lower
#print axioms signed_minimum_attained
#print axioms factored_attains_signed_minimum

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum
