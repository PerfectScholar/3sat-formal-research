import AffineConditionalSyndromeCubeProjection
import ResidualWideClauseCount
import ResidualWideSignedBlockMinimum

/-! Bound auxiliary compression using the capacity of the critical inner formula. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.WideCapacity

open Cslib.Logic.PL CanonicalResidual.WideAuxiliary
open CanonicalResidual.WideAuxiliary.CriticalCore

private theorem critical_nodup {f : CNF Nat} (critical : Critical f) : f.Nodup := by
  have sub : f.dedup.Sublist f := List.dedup_sublist _
  have eq : f.dedup.length = f.length := by
    by_contra smaller
    have bound := sub.length_le
    obtain ⟨a,yes⟩ := critical.proper _ sub (by omega)
    apply critical.unsat
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_dedup.mpr hr)⟩
  rw [← sub.eq_of_length eq]
  exact List.nodup_dedup _

private noncomputable def alphabet (aux : Finset Nat) : Clause Nat :=
  aux.toList.flatMap fun v => [(v,false),(v,true)]

private theorem mem_alphabet {aux : Finset Nat} {l : Literal Nat} (used : l.1 ∈ aux) :
    l ∈ alphabet aux := by
  rcases l with ⟨v,b⟩
  refine List.mem_flatMap.mpr ⟨v,Finset.mem_toList.mpr used,?_⟩
  cases b <;> simp

private theorem alphabet_length (aux : Finset Nat) : (alphabet aux).length = 2*aux.card := by
  simp [alphabet,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

private def shortRows (aux : Finset Nat) (n : Nat) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => decide ((inner aux r).length = n)

private theorem catalog_len {f : CNF Nat} {aux : Finset Nat} {n : Nat}
    (critical : Critical (f.map (inner aux))) (catalog : CNF Nat)
    (has : ∀ c, c.length = n → (∀ l ∈ c, l ∈ alphabet aux) → c ∈ catalog) :
    (shortRows aux n f).length ≤ catalog.length := by
  let chosen := (shortRows aux n f).map (inner aux)
  have sub : chosen.Sublist (f.map (inner aux)) := List.filter_sublist.map _
  have unique := (critical_nodup critical).sublist sub
  have inside : chosen ⊆ catalog := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    apply has _
    · exact of_decide_eq_true (List.mem_filter.mp hr).2
    · intro l hl
      exact mem_alphabet (of_decide_eq_true (List.mem_filter.mp hl).2)
  simpa only [chosen,List.length_map] using unique.length_le_of_subset inside

private theorem count0 {f : CNF Nat} {aux : Finset Nat} (critical : Critical (f.map (inner aux))) :
    (shortRows aux 0 f).length ≤ 1 :=
  catalog_len critical [[]] (fun c z _ => by simp [List.length_eq_zero_iff.mp z])

private theorem count1 {f : CNF Nat} {aux : Finset Nat} (critical : Critical (f.map (inner aux))) :
    (shortRows aux 1 f).length ≤ 2*aux.card := by
  let catalog := (alphabet aux).map (fun l => [l])
  have cap := catalog_len critical catalog (n := 1) (fun c one hl => by
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
    exact List.mem_map_of_mem (hl l List.mem_cons_self))
  simpa only [catalog,List.length_map,alphabet_length] using cap

private theorem count2 {f : CNF Nat} {aux : Finset Nat} (critical : Critical (f.map (inner aux))) :
    (shortRows aux 2 f).length ≤ (2*aux.card)^2 := by
  let catalog := (alphabet aux).flatMap fun l => (alphabet aux).map fun m => [l,m]
  have cap := catalog_len critical catalog (n := 2) (fun c two hl => by
    rcases c with _ | ⟨l,_ | ⟨m,tail⟩⟩ <;> simp at two
    subst tail
    exact List.mem_flatMap.mpr ⟨l,hl l (by simp),List.mem_map_of_mem (hl m (by simp))⟩)
  simpa [catalog,List.length_flatMap,List.map_const',List.sum_replicate,pow_two,alphabet_length] using cap

private theorem row_mass (aux : Finset Nat) (r : Clause Nat) :
    (inner aux r).length + (outer aux r).length = r.length := by
  simpa only [CriticalCore.inner,outer,List.length_append,decide_not] using
    (List.filter_append_perm (fun l : Literal Nat => decide (l.1 ∈ aux)) r).length_eq

private theorem outer_mass {f : CNF Nat} {aux : Finset Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    mass (f.map (outer aux)) ≤
      3*(shortRows aux 0 f).length + 2*(shortRows aux 1 f).length + (shortRows aux 2 f).length := by
  induction f with
  | nil => simp [mass,shortRows]
  | cons r rs ih =>
    have rest := ih (fun t used => width t (List.mem_cons_of_mem _ used))
    have small := width r List.mem_cons_self
    have parts := row_mass aux r
    have cap : (inner aux r).length ≤ 3 := by omega
    have measured : mass ((r::rs).map (outer aux)) = (outer aux r).length + mass (rs.map (outer aux)) := by
      simp only [mass,List.map_cons,List.flatten_cons,List.length_append]
    have counted (n : Nat) :
        (shortRows aux n (r::rs)).length =
          (shortRows aux n rs).length + (if (CriticalCore.inner aux r).length = n then 1 else 0) := by
      by_cases same : (CriticalCore.inner aux r).length = n <;> simp [shortRows,same]
    rw [measured,counted,counted,counted]
    generalize (inner aux r).length = k at cap parts ⊢
    interval_cases k <;> norm_num <;> omega

theorem critical_quadratic_capacity {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (critical : Critical (f.map (inner aux))) :
    mass (f.map (outer aux)) ≤ (2*aux.card)^2 + 4*aux.card + 3 := by
  have a := count0 critical
  have b := count1 critical
  have c := count2 critical
  have upper := outer_mass (aux := aux) width
  omega

theorem auxiliary_quadratic_lower {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux target) (distinct : target.Nodup)
    {a : Nat → Bool} (rejects : ¬ target.eval a = true) :
    target.length ≤ (2*aux.card)^2 + 4*aux.card + 3 := by
  obtain ⟨raw,sub,crit,all⟩ := critical_boundary exact rejects
  exact (distinct.length_le_of_subset all).trans
    (critical_quadratic_capacity (fun r hr => width r (sub.subset hr)) crit)

private theorem sign_compl (a : Bool) : (!a) ≠ a := by cases a <;> decide

theorem signed_width_lower {g : CNF Nat} {block : Finset Nat} {sign : Nat → Bool}
    (exact : ∀ a, g.eval a = true ↔ BlockHit block sign a) :
    ∃ r ∈ g, block.card ≤ r.length := by
  classical
  let off (v : Nat) := !(sign v)
  have bad : g.eval off ≠ true := fun ok => by
    obtain ⟨v,_,yes⟩ := (exact off).mp ok
    exact sign_compl (sign v) yes
  have witness : ∃ r ∈ g, r.eval off ≠ true := by
    by_contra no
    exact bad ((CNF.eval_eq_true_iff ..).mpr fun r hr => by
      by_contra nf
      exact no ⟨r,hr,nf⟩)
  obtain ⟨r,hr,nf⟩ := witness
  have vars : block ⊆ (r.map Prod.fst).toFinset := by
    intro v hv
    let on := Function.update off v (sign v)
    have yes : g.eval on = true := (exact on).mpr ⟨v,hv,by simp [on]⟩
    obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r hr)
    by_cases same : l.1 = v
    · exact List.mem_toFinset.mpr (same ▸ List.mem_map_of_mem hl)
    · exact (nf ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [on,Function.update_of_ne same] using eq⟩)).elim
  exact ⟨r,hr,(Finset.card_le_card vars).trans (by simpa using List.toFinset_card_le (r.map Prod.fst))⟩

theorem signed_seven_needs_four {f : CNF Nat} {aux block : Finset Nat} {sign : Nat → Bool}
    (large : 7 ≤ block.card) (external : Disjoint block aux)
    (exact : ∀ a, ExtendsBy f aux a ↔ BlockHit block sign a)
    (width : ∀ r ∈ f, r.length ≤ 3) : 4 ≤ aux.card := by
  classical
  by_contra short
  have three := signed_block_needs_three (by omega) external exact width
  have count : aux.card = 3 := by omega
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp count
  let e : CubeProjection.Ends := (x,y,z)
  have distinct : CubeProjection.Distinct e := ⟨xy,xz,yz⟩
  have same : (CubeProjection.names e).toFinset = aux := by
    ext v
    simp [CubeProjection.names,e,eq]
  let g := CubeProjection.project e f
  have projected (a : Nat → Bool) : g.eval a = true ↔ BlockHit block sign a := by
    rw [CubeProjection.project_exact distinct width,← exact a]
    simp only [ExtendsBy,← same,List.mem_toFinset]
  obtain ⟨r,hr,needs⟩ := signed_width_lower projected
  have bound := CubeProjection.project_width width r hr
  omega

end BooleanWitnessAlgebra.Conditional.Syndrome.WideCapacity
