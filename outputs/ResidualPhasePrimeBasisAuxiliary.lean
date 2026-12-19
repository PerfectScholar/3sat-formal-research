import ResidualPhasePrimeBasis

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL
open WideAuxiliary (ExtendsBy)
open WideAuxiliary.CriticalCore (outer)
open DisjointTails (auxiliaryRows auxiliaryRows_spec chargedExterior charged_capacity)

def Extensional (g : CNF Nat) (aux : Finset Nat) (f : Key) : Prop :=
  ∀ a, ExtendsBy g aux a ↔ Holds a f

def wideLiterals (f : Key) : Row := ((minimal f).filter fun r => 3 < r.card).biUnion id
def allLiterals (f : Key) : Row := (minimal f).biUnion id

private theorem deny_value {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {r : Row} (hr : r ∈ minimal f) {l : Literal Nat} (hl : l ∈ r) : deny sign r l.1 = !l.2 := by
  have signed := aligned r (minimal_subset _ hr) l hl
  have same : (l.1,sign l.1) = l := Prod.ext rfl signed.symm
  rw [deny,same,ite_eq_left hl,signed]

theorem prime_no_capture {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux f)
    {r : Row} (hr : r ∈ minimal f) {l : Literal Nat} (hl : l ∈ r) : l.1 ∉ aux := by
  intro inside
  obtain ⟨b,agrees,model⟩ := (exactRep _).mpr (deny_repair aligned hr hl)
  have different (v : Nat) (off : v ∉ aux) : v ≠ l.1 := by
    intro same
    subst v
    exact off inside
  exact deny_minimal_false aligned hr ((exactRep _).mp
    ⟨b,fun v off => (agrees v off).trans (Function.update_of_ne (different v off) ..),model⟩)

private theorem prime_exposed {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux f)
    {r : Row} (hr : r ∈ minimal f) {l : Literal Nat} (hl : l ∈ r) :
    ∃ reset : Nat → Bool, (∀ v ∉ aux, reset v = deny sign r v) ∧ ∃ c ∈ g, c.eval reset = false ∧ l ∈ c := by
  classical
  let base := deny sign r
  obtain ⟨solve,agrees,works⟩ := (exactRep _).mpr (deny_repair aligned hr hl)
  let reset := Function.update solve l.1 (!l.2)
  have agreeReset (v : Nat) (off : v ∉ aux) : reset v = base v := by
    by_cases atName : v = l.1
    · subst v
      simp only [reset,Function.update_self,base,deny_value aligned hr hl]
    · exact (Function.update_of_ne atName ..).trans ((agrees v off).trans (Function.update_of_ne atName ..))
  have rejects : g.eval reset ≠ true := fun sat =>
    deny_minimal_false aligned hr ((exactRep base).mp ⟨reset,agreeReset,sat⟩)
  obtain ⟨c,hc⟩ := not_forall.mp (mt (CNF.eval_eq_true_iff reset g).mpr rejects)
  obtain ⟨seen,bad⟩ := not_imp.mp hc
  have fails : c.eval reset = false := Bool.eq_false_iff.mpr bad
  have lIn : l ∈ c := by
    have forced := BinaryBasis.required_literal fails ((CNF.eval_eq_true_iff ..).mp works c seen)
      (fun v off => (Function.update_of_ne off ..).symm)
    simpa only [reset,Function.update_self,Bool.not_not,Prod.mk.eta] using forced
  exact ⟨reset,agreeReset,c,seen,fails,lIn⟩

theorem wide_prime_charge {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux f) (width : ∀ c ∈ g, c.length ≤ 3)
    {r : Row} (hr : r ∈ minimal f) (wide : 3 < r.card) {l : Literal Nat} (hl : l ∈ r) :
    l ∈ chargedExterior g aux := by
  classical
  let base := deny sign r
  obtain ⟨reset,agreeReset,c,seen,fails,lIn⟩ := prime_exposed aligned exactRep hr hl
  have tag : c ∈ auxiliaryRows g aux := by
    apply auxiliaryRows_spec.mpr
    refine ⟨seen,?_⟩
    by_contra none
    have outside (k : Literal Nat) (inC : k ∈ c) : k.1 ∉ aux := fun internal => none ⟨k,inC,internal⟩
    have atBase : c.eval base = false :=
      (SharedRelay.clause_agrees (fun k hk => agreeReset k.1 (outside k hk))).symm.trans fails
    have all (k : Literal Nat) (hk : k ∈ r) : k ∈ c := by
      let repaired := Function.update base k.1 k.2
      obtain ⟨b,same,model⟩ := (exactRep repaired).mpr (deny_repair aligned hr hk)
      have passed : c.eval repaired = true :=
        (SharedRelay.clause_agrees (fun t ht => same t.1 (outside t ht))).symm.trans
          ((CNF.eval_eq_true_iff ..).mp model c seen)
      have forced := BinaryBasis.required_literal atBase passed (fun v off => Function.update_of_ne off ..)
      simpa only [base,deny_value aligned hr hk,Bool.not_not,Prod.mk.eta] using forced
    have sub : r.toList ⊆ c := fun k hk => all k (Finset.mem_toList.mp hk)
    have bound := (Finset.nodup_toList r).length_le_of_subset sub
    rw [Finset.length_toList] at bound
    exact Nat.not_le_of_gt wide (bound.trans (width c seen))
  have exterior : l ∈ outer aux c := List.mem_filter.mpr ⟨lIn,decide_eq_true (prime_no_capture aligned exactRep hr hl)⟩
  exact List.mem_flatten.mpr ⟨outer aux c,List.mem_map_of_mem tag,exterior⟩

theorem wide_literal_capacity {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux f) (width : ∀ c ∈ g, c.length ≤ 3) :
    (wideLiterals f).card ≤ 2 * (auxiliaryRows g aux).length := by
  have cover : (wideLiterals f).toList ⊆ chargedExterior g aux := by
    intro l hl
    have hit := Finset.mem_toList.mp hl
    obtain ⟨r,hr,seen⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨prime,wide⟩ := Finset.mem_filter.mp hr
    exact wide_prime_charge aligned exactRep width prime wide seen
  have count := ((Finset.nodup_toList _).length_le_of_subset cover).trans (charged_capacity g aux width)
  simpa only [Finset.length_toList] using count

private theorem all_outer_capacity (g : CNF Nat) (aux : Finset Nat) (width : ∀ c ∈ g, c.length ≤ 3) :
    ((g.map (outer aux)).flatten).length + (auxiliaryRows g aux).length ≤ 3 * g.length := by
  induction g with
  | nil => simp [auxiliaryRows]
  | cons c g ih =>
    have rest := ih (fun r hr => width r (List.mem_cons_of_mem _ hr))
    have first := width c List.mem_cons_self
    cases h : c.any (fun l : Literal Nat => decide (l.1 ∈ aux))
    · have room : (outer aux c).length ≤ c.length := List.filter_sublist.length_le
      simp only [auxiliaryRows,List.filter_cons,h,Bool.false_eq_true,ite_false,List.map_cons,
        List.flatten_cons,List.length_append,List.length_cons] at rest ⊢
      omega
    · have used : c ∈ auxiliaryRows (c :: g) aux := List.mem_filter.mpr ⟨List.mem_cons_self,h⟩
      have room := DisjointTails.outer_slots width used
      simp only [auxiliaryRows,List.filter_cons,h,ite_true,List.map_cons,List.flatten_cons,
        List.length_append,List.length_cons] at rest ⊢
      omega

theorem mixed_literal_capacity {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign)
    {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux f) (width : ∀ c ∈ g, c.length ≤ 3) :
    2 * (allLiterals f).card + (wideLiterals f).card ≤ 6 * g.length := by
  have cover : (allLiterals f).toList ⊆ (g.map (outer aux)).flatten := by
    intro l hl
    obtain ⟨r,hr,hit⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp hl)
    obtain ⟨_,_,c,hc,_,seen⟩ := prime_exposed aligned exactRep hr hit
    exact List.mem_flatten.mpr ⟨outer aux c,List.mem_map_of_mem hc,
      List.mem_filter.mpr ⟨seen,decide_eq_true (prime_no_capture aligned exactRep hr hit)⟩⟩
  have full := (Finset.nodup_toList _).length_le_of_subset cover
  rw [Finset.length_toList] at full
  have hard := wide_literal_capacity aligned exactRep width
  have slots := all_outer_capacity g aux width
  omega

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.wide_literal_capacity
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.mixed_literal_capacity
