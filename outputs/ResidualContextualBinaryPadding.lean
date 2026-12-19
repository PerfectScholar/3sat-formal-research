import ResidualContextualBinaryLocal
import ResidualContextualBinaryExamples

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL DistinctSupports

def template : CNF (Fin 7) := signCycle.relabel (Fin.ofNat 7)

def address (v : Nat) (i : Fin 7) : Nat := 7*v + i.val

def center (v : Nat) : Nat := address v 0

def block (v : Nat) : CNF Nat := template.relabel (address v)

def attach (f : CNF Nat) : CNF Nat := f.relabel center ++ f.distinctVars.flatMap block

theorem address_inj {u v : Nat} {i j : Fin 7} (same : address u i = address v j) : u = v ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold address at same
  exact ⟨by omega,Fin.ext (by omega)⟩

theorem center_inj : Function.Injective center := fun _ _ h => (address_inj h).1

@[simp] theorem address_div (v : Nat) (i : Fin 7) : address v i / 7 = v := by
  unfold address
  have := i.isLt
  omega

@[simp] theorem address_mod (v : Nat) (i : Fin 7) : (Fin.ofNat 7 (address v i)) = i := by
  apply Fin.ext
  change (7*v + i.val) % 7 = i.val
  have := i.isLt
  omega

private theorem template_distinct : DistinctThree template := by
  have run : (template.all fun r => decide (r.length = 3 ∧ (support r).card = 3) &&
      template.all (fun s => decide (support r = support s → r = s))) = true := by decide +kernel
  constructor
  · intro r hr
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp run r hr)).1
  · intro r hr s hs eq
    have inner := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp run r hr)).2
    exact (of_decide_eq_true (List.all_eq_true.mp inner s hs)) eq

theorem block_distinct (v : Nat) : DistinctThree (block v) :=
  SupportBlindReduction.distinct_relabel (address v) (fun _ _ h => (address_inj h).2) _ template_distinct

theorem core_origin {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel center) {w : Nat} (used : w ∈ support r) :
    ∃ v ∈ f.distinctVars, w = center v := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  rw [SupportBlindReduction.support_relabel] at used
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp used
  obtain ⟨l,hl,lv⟩ := support_mem.mp hv
  exact ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,l.2,by simpa [← lv] using hl⟩),eq.symm⟩

theorem block_origin {v : Nat} {r : Clause Nat} (hr : r ∈ block v) {w : Nat} (used : w ∈ support r) :
    ∃ i : Fin 7, w = address v i := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  rw [SupportBlindReduction.support_relabel] at used
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp used
  exact ⟨i,eq.symm⟩

theorem row_cases {f : CNF Nat} {r : Clause Nat} (hr : r ∈ attach f) :
    r ∈ f.relabel center ∨ ∃ v ∈ f.distinctVars, r ∈ block v := by
  rcases List.mem_append.mp hr with old | fresh
  · exact .inl old
  · exact .inr (List.mem_flatMap.mp fresh)

theorem attached_block {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {r : Clause Nat} (hr : r ∈ block v) :
    r ∈ attach f := List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩)

theorem vars_address {f : CNF Nat} {w : Nat} (used : w ∈ (attach f).vars) :
    ∃ v ∈ f.distinctVars, ∃ i : Fin 7, w = address v i := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  have supp : w ∈ support r := support_mem.mpr ⟨(w,b),lit,rfl⟩
  rcases row_cases hr with old | ⟨v,hv,fresh⟩
  · obtain ⟨v,hv,eq⟩ := core_origin old supp
    exact ⟨v,hv,0,eq⟩
  · exact ⟨v,hv,block_origin fresh supp⟩

private theorem private_name {v : Nat} {r : Clause Nat} (hr : r ∈ block v) :
    ∃ i : Fin 7, i ≠ 0 ∧ address v i ∈ support r := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have test : (template.all fun row => row.any fun l => decide (l.1 ≠ 0)) = true := by decide +kernel
  obtain ⟨l,hl,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp test s hs)
  rw [SupportBlindReduction.support_relabel]
  exact ⟨l.1,of_decide_eq_true b,Finset.mem_image.mpr ⟨l.1,support_mem.mpr ⟨l,hl,rfl⟩,rfl⟩⟩

private theorem mixed {f : CNF Nat} {v : Nat} {r s : Clause Nat}
    (old : r ∈ f.relabel center) (fresh : s ∈ block v) : support r ≠ support s := by
  intro same
  obtain ⟨i,privateIndex,used⟩ := private_name fresh
  obtain ⟨w,_,eq⟩ := core_origin old (same.symm ▸ used)
  exact privateIndex (address_inj eq).2

theorem attach_distinct {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (attach f) := by
  have src := SupportBlindReduction.distinct_relabel center center_inj f shape
  constructor
  · intro r hr
    rcases row_cases hr with old | ⟨v,_,fresh⟩
    · exact src.1 r old
    · exact (block_distinct v).1 r fresh
  · intro r hr s hs same
    rcases row_cases hr with old | ⟨v,_,fresh⟩ <;> rcases row_cases hs with old' | ⟨w,_,fresh'⟩
    · exact src.2 r old s old' same
    · exact (mixed old fresh' same).elim
    · exact (mixed old' fresh same.symm).elim
    · obtain ⟨i,_,used⟩ := private_name fresh
      obtain ⟨j,eq⟩ := block_origin fresh' (same ▸ used)
      have vw := (address_inj eq).1
      subst w
      exact (block_distinct v).2 r fresh s fresh' same

theorem attach_length (f : CNF Nat) : (attach f).length = f.length + 7*f.distinctVars.length := by
  have count (xs : List Nat) : (xs.flatMap block).length = 7*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rows : (block x).length = 7 := rfl
      rw [List.flatMap_cons,List.length_append,rows,ih,List.length_cons]
      omega
  simp only [attach,List.length_append,count,CNF.relabel,List.length_map]

private theorem uniform_model (b : Bool) : template.eval (fun _ => b) = true := by
  cases b <;> decide +kernel

def lift (a : Nat → Bool) (w : Nat) : Bool := a (w / 7)

theorem attach_exact (f : CNF Nat) (a : Nat → Bool) : f.eval a = true ↔ ∃ b : Nat → Bool,
    (∀ v, b (center v) = a v) ∧ (attach f).eval b = true := by
  constructor
  · intro model
    have restore (v : Nat) : lift a (center v) = a v := by simp [lift,center]
    refine ⟨lift a,restore,?_⟩
    rw [attach,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,CNF.eval_flatMap_eq_true_iff]
    refine ⟨by simpa [show lift a ∘ center = a from funext restore] using model,?_⟩
    intro v _
    rw [block,CNF.eval_relabel,show lift a ∘ address v = fun _ => a v from funext (fun i => by simp [lift])]
    exact uniform_model (a v)
  · rintro ⟨b,agrees,model⟩
    rw [attach,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,show b ∘ center = a from funext agrees] at model
    exact model.1

theorem attach_sat (f : CNF Nat) : (attach f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ center,(attach_exact f _).mpr ⟨b,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (attach_exact f a).mp model
    exact ⟨b,good⟩

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.attach_distinct
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.attach_exact
