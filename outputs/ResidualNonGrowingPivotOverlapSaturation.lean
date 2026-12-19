import ResidualNonGrowingPivotOverlapNative

namespace CanonicalResidual.NonGrowingPivot.Overlap

open Cslib.Logic.PL
open PropagationRepair (opposite)

set_option maxHeartbeats 1100000

private theorem occurs_of_covered {f template : CNF Nat} {r : Clause Nat}
    (check : covered f template = true) (hr : r ∈ template) {l : Lit} (hl : l ∈ r) :
    l ∈ f.flatten := by
  obtain ⟨q,hq,equal⟩ := covered_row check hr
  exact List.mem_flatten.mpr ⟨q,hq,(equal l).mpr hl⟩

private theorem both_signs {f : CNF Nat} {t : Anchor} {l : Lit}
    (check : covered f (packet t l) = true) (b : Bool) : (l.1,b) ∈ f.flatten := by
  have on : l ∈ f.flatten :=
    occurs_of_covered check (r := [t.1,t.2.1,l]) (by simp [packet,common,other,mirrored]) (by simp)
  have off : opposite l ∈ f.flatten :=
    occurs_of_covered check (r := [opposite t.1,opposite t.2.1,opposite l])
      (by simp [packet,common,other,mirrored]) (by simp)
  obtain ⟨v,s⟩ := l
  cases s <;> cases b <;> first | exact on | exact off

private theorem prime_literals {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    ∀ b : Bool, (p.1.1,b) ∈ f.flatten := by
  obtain ⟨_,_,left,_⟩ := pick_spec h
  exact both_signs left

private theorem other_live {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    p.2.1 ∈ f.distinctVars := by
  obtain ⟨_,_,_,right⟩ := pick_spec h
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp (both_signs right false)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,false,hl⟩)

private theorem relabel_literals {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    (relabel p f).flatten ⊆ f.flatten := by
  intro l used
  obtain ⟨q,hq,hl⟩ := List.mem_flatten.mp used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  by_cases atTail : x.1 = p.2.1
  · simpa [SignedPropagationSubstitution.rename,substitute,atTail] using
      (prime_literals h (SignedPropagationSubstitution.signedValue x.2 (p.1.2 ^^ p.2.2)))
  · simpa [SignedPropagationSubstitution.rename,substitute,atTail,
      SignedPropagationSubstitution.signedValue] using
      (show x ∈ f.flatten from List.mem_flatten.mpr ⟨r,hr,hx⟩)

theorem contract_literals {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    (contract f p).flatten ⊆ f.flatten := by
  intro l hl
  by_cases same : p.1.1 = p.2.1
  · simp [contract,same] at hl
  · have normalized : l ∈ (normalize (relabel p f)).flatten := by
      simpa [contract,same] using hl
    exact relabel_literals h (normalize_subset_literals _ normalized)

theorem contract_length {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    (contract f p).length ≤ f.length := by
  by_cases same : p.1.1 = p.2.1
  · obtain ⟨r,used,_⟩ := List.exists_of_findSome?_eq_some h
    have nonempty := List.length_pos_of_mem used
    simp only [contract,same,beq_self_eq_true,ite_true,List.length_singleton]
    omega
  · simpa [contract,same,relabel] using normalize_length (relabel p f)

private theorem contract_removes {f : CNF Nat} {p : Alias} :
    p.2.1 ∉ (contract f p).distinctVars := by
  intro live
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  have seen := List.mem_flatten.mpr ⟨r,hr,hl⟩
  by_cases same : p.1.1 = p.2.1
  · simp [contract,same] at seen
  · have here : (p.2.1,b) ∈ (normalize (relabel p f)).flatten := by
      simpa [contract,same] using seen
    obtain ⟨q,hq,inside⟩ := List.mem_flatten.mp (normalize_subset_literals _ here)
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨l,_,eq⟩ := List.mem_map.mp inside
    have nameEq := congrArg (fun l : Lit => l.1) eq
    by_cases target : l.1 = p.2.1 <;>
      simp [SignedPropagationSubstitution.rename,substitute,target,same] at nameEq

theorem contract_decreases {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    (contract f p).distinctVars.length < f.distinctVars.length := by
  have sub : (contract f p).distinctVars.toFinset ⊆ f.distinctVars.toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    obtain ⟨q,hq,hx⟩ := List.mem_flatten.mp (contract_literals h (List.mem_flatten.mpr ⟨r,hr,hl⟩))
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,hx⟩))
  have smaller : (contract f p).distinctVars.toFinset ⊂ f.distinctVars.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro eq
    have bad : p.2.1 ∈ (contract f p).distinctVars.toFinset := by
      rw [eq]
      exact List.mem_toFinset.mpr (other_live h)
    exact contract_removes (List.mem_toFinset.mp bad)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] using Finset.card_lt_card smaller

theorem contract_row_nodup (f : CNF Nat) (p : Alias) : ∀ r ∈ contract f p,r.Nodup := by
  by_cases same : p.1.1 = p.2.1
  · simp [contract,same]
  · simpa [contract,same] using (fun r (h : r ∈ normalize (relabel p f)) => normalize_row_nodup _ h)

def advance (f : CNF Nat) : CNF Nat :=
  (pick f).elim (NonGrowingPivot.step f) (contract f)

theorem advance_sat (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases hit : pick f with
  | none => simpa [advance,hit] using NonGrowingPivot.step_sat f
  | some p => simpa [advance,step,hit] using step_sat f

theorem advance_length (f : CNF Nat) : (advance f).length ≤ f.length := by
  cases hit : pick f with
  | none => simpa [advance,hit] using NonGrowingPivot.step_length f
  | some p => simpa [advance,hit] using contract_length hit

theorem advance_literals (f : CNF Nat) : (advance f).flatten ⊆ f.flatten := by
  cases hit : pick f with
  | none => simpa [advance,hit] using NonGrowingPivot.step_literals f
  | some p => simpa [advance,hit] using contract_literals hit

theorem advance_row_nodup {f : CNF Nat} (clean : ∀ r ∈ f,r.Nodup) :
    ∀ r ∈ advance f,r.Nodup := by
  cases hit : pick f with
  | none => simpa [advance,hit] using NonGrowingPivot.step_row_nodup clean
  | some p => simpa [advance,hit] using contract_row_nodup f p

def Fixed (f : CNF Nat) : Prop := pick f = none ∧ NonGrowingPivot.pick f = none

theorem advance_of_fixed {f : CNF Nat} (h : Fixed f) : advance f = f := by
  simp [advance,h.1,NonGrowingPivot.step_fixed_of_none h.2]

theorem advance_decreases {f : CNF Nat} (h : ¬ Fixed f) :
    (advance f).distinctVars.length < f.distinctVars.length := by
  cases hit : pick f with
  | some p => simpa [advance,hit] using contract_decreases hit
  | none =>
    cases pivot : NonGrowingPivot.pick f with
    | some v => simpa [advance,hit] using NonGrowingPivot.step_decreases_names pivot
    | none => exact (h ⟨hit,pivot⟩).elim

theorem iterate_advance_sat (f : CNF Nat) (n : Nat) :
    ((advance^[n]) f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_sat _).trans ih

theorem iterate_advance_fixed {f : CNF Nat} {n : Nat} (enough : f.distinctVars.length ≤ n) :
    Fixed ((advance^[n]) f) := by
  induction n generalizing f with
  | zero =>
    change Fixed f
    by_contra miss
    have fewer := advance_decreases miss
    omega
  | succ n ih =>
    by_cases done : Fixed f
    · rwa [Function.iterate_fixed (advance_of_fixed done)]
    · rw [Function.iterate_succ_apply]
      have fewer := advance_decreases done
      exact ih (by omega)

def saturate (f : CNF Nat) : CNF Nat :=
  let g := normalize f
  (advance^[g.distinctVars.length]) g

theorem saturate_sat (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable :=
  (iterate_advance_sat _ _).trans (normalize_sat f)

theorem saturate_fixed (f : CNF Nat) : Fixed (saturate f) := iterate_advance_fixed le_rfl

section Native

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

theorem advance_poly : ComputableInPolyTime advance encCNF encCNF :=
  optionElimWithInput (body := contract) pick_poly NonGrowingPivot.step_poly contract_poly

private def invariant (f : CNF Nat) (_ : Nat) (g : CNF Nat) : Prop :=
  g.length ≤ f.length ∧ g.flatten ⊆ f.flatten ∧ ∀ r ∈ g,r.Nodup

private theorem initial (f : CNF Nat) : invariant f 0 (normalize f) :=
  ⟨normalize_length f,normalize_subset_literals f,fun _ => normalize_row_nodup f⟩

private theorem preserve {f g : CNF Nat} {i : Nat} (h : invariant f i g) :
    invariant f (i+1) (advance g) :=
  ⟨(advance_length g).trans h.1,fun _ used => h.2.1 (advance_literals g used),
    advance_row_nodup h.2.2⟩

theorem saturate_poly : ComputableInPolyTime saturate encCNF encCNF := by
  have vars := (CNF.computableInPolyTime_distinctVars encNat).comp normalize_poly
  have rounds := (length_list encNat).comp vars
  have n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  have row := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  have size : PolyBounded (fun f => (encCNF f).length) NonGrowingPivot.storage :=
    n.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact (iterate_spec rounds normalize_poly advance_poly invariant initial
    (fun _ _ _ _ h => preserve h) size
    (fun _ _ _ _ h => storage_of_rows h.1 h.2.1 h.2.2)).1

end Native

end CanonicalResidual.NonGrowingPivot.Overlap
