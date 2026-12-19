import ResidualConsequenceSubsumption
import ResidualLocalRefutation

/-! Uniform triples give no nonconstant affine equations from subsumed clauses. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (certifies)
open LocalRefutation (Extends Survives certifies_false_of_local_assignment)

def Compatible (f : CNF Nat) (seeds : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ r ∈ f, (∀ l ∈ r, l.1 ∈ seeds) → r.eval a = true

def ExtendsSmall (f : CNF Nat) : Prop :=
  ∀ (seeds : Finset Nat), seeds.card ≤ 3 → ∀ a, Compatible f seeds a →
    ∃ domain b, Extends seeds a domain b ∧ Survives 2 f domain b

private theorem false_literal {r : Clause Nat} {a : Nat → Bool} (no : r.eval a = false)
    {l : Literal Nat} (hl : l ∈ r) : a l.1 ≠ l.2 := by
  intro yes
  have invalid := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩
  rw [no] at invalid
  contradiction

private theorem false_bits_agree {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem certifies_explained_of_extendsSmall {f : CNF Nat} (extend : ExtendsSmall f)
    {r : Clause Nat} (small : r.length ≤ 3) (yes : certifies f r = true) : Explained f r := by
  classical
  by_contra missing
  have bad : ∃ a, r.eval a = false := by
    by_contra all
    apply missing
    refine .inl fun a => ?_
    cases h : r.eval a
    · exact (all ⟨a,h⟩).elim
    · rfl
  obtain ⟨a,no⟩ := bad
  let seeds := (r.map Prod.fst).toFinset
  have enough : seeds.card ≤ 3 := (List.toFinset_card_le _).trans (by simpa using small)
  have good : Compatible f seeds a := by
    intro q hq names
    cases value : q.eval a
    · exfalso
      apply missing
      refine .inr ⟨q,hq,?_⟩
      intro l hl
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (names l hl))
      have apart := false_literal no hm
      have other := false_literal value hl
      rw [eq] at apart
      have same : m = l := Prod.ext eq (false_bits_agree apart other)
      exact same ▸ hm
    · rfl
  obtain ⟨domain,b,lift,safe⟩ := extend seeds enough a good
  have seen (l : Literal Nat) (hl : l ∈ r) : l.1 ∈ seeds :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  have remains : r.eval b = false := by
    apply Bool.eq_false_iff.mpr
    intro truth
    obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff ..).mp truth
    exact false_literal no hl ((lift.2 l.1 (seen l hl)).symm.trans eq)
  have fail := certifies_false_of_local_assignment safe (fun l hl => lift.1 (seen l hl)) remains
  rw [fail] at yes
  contradiction

def UniformTernary (f : CNF Nat) : Prop :=
  ∀ r ∈ f, r.length = 3 ∧ (r.map Prod.fst).Nodup ∧ ∃ b : Bool, ∀ l ∈ r, l.2 = b

private theorem names_card_three {f : CNF Nat} (shape : UniformTernary f) {q : Clause Nat}
    (used : q ∈ f) : (q.map Prod.fst).toFinset.card = 3 := by
  rw [List.toFinset_card_of_nodup (shape q used).2.1, List.length_map,(shape q used).1]

private theorem vars_sub {q : Clause Nat} {s : Finset Nat} (inside : ∀ l ∈ q, l.1 ∈ s) :
    (q.map Prod.fst).toFinset ⊆ s := by
  intro v used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
  exact inside l hl

private theorem compatible_few {f : CNF Nat} (shape : UniformTernary f) {s : Finset Nat}
    (few : s.card < 3) (a : Nat → Bool) : Compatible f s a := by
  intro q hq inside
  have size := Finset.card_le_card (vars_sub inside)
  rw [names_card_three shape hq] at size
  omega

private theorem compatible_mixed {f : CNF Nat} (shape : UniformTernary f)
    {s : Finset Nat} (small : s.card ≤ 3) {a : Nat → Bool}
    {x z : Nat} (xIn : x ∈ s) (zIn : z ∈ s) (tx : a x = true) (fz : a z = false) :
    Compatible f s a := by
  intro q hq inside
  have same := Finset.eq_of_subset_of_card_le (vars_sub inside)
    (by rw [names_card_three shape hq]; exact small)
  obtain ⟨sign,oneSign⟩ := (shape q hq).2.2
  have inRow (v : Nat) (hv : v ∈ s) : (v,sign) ∈ q := by
    have member : v ∈ (q.map Prod.fst).toFinset := same.symm ▸ hv
    obtain ⟨l,hl,name⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have eq : l = (v,sign) := Prod.ext name (oneSign l hl)
    exact eq ▸ hl
  apply (Clause.eval_eq_true_iff ..).mpr
  cases sign
  · exact ⟨(z,false),inRow z zIn,fz⟩
  · exact ⟨(x,true),inRow x xIn,tx⟩

private theorem equation_known_on_scope {f : CNF Nat} {e : AffineEquation Nat}
    (explains : ∀ r ∈ AffineScopes.clauses e.vars e.rhs, Explained f r)
    {a : Nat → Bool} (safe : Compatible f e.vars.toFinset a) : e.Holds a := by
  apply (AffineScopes.clauses_eval ..).mp
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  apply explained_eval (explains r hr)
  intro q hq sub
  apply safe q hq
  intro l hl
  exact List.mem_toFinset.mpr ((AffineScopes.scopes_of_clause hr) ▸ List.mem_map_of_mem (sub hl))

private theorem mixed_parity_fails {f : CNF Nat} (shape : UniformTernary f)
    {x y z : Nat} (different : [x,y,z].Nodup) (rhs : Bool) :
    ∃ a : Nat → Bool, Compatible f ([x,y,z] : List Nat).toFinset a ∧
      ¬ (AffineEquation.mk [x,y,z] rhs).Holds a := by
  have xy : x ≠ y := fun h => (List.nodup_cons.mp different).1 (by simp [h])
  have xz : x ≠ z := fun h => (List.nodup_cons.mp different).1 (by simp [h])
  have yz : y ≠ z := fun h => (List.nodup_cons.mp (List.nodup_cons.mp different).2).1 (by simp [h])
  let a (v : Nat) : Bool := decide (v = x ∨ (rhs = true ∧ v = y))
  have first : a x = true := by simp [a]
  have mid : a y = rhs := by cases rhs <;> simp [a,Ne.symm xy]
  have last : a z = false := by simp [a,Ne.symm xz,Ne.symm yz]
  refine ⟨a,compatible_mixed shape (by simpa using List.toFinset_card_le ([x,y,z] : List Nat))
    (by simp) (by simp) first last,?_⟩
  change a x + (a y + (a z + 0)) ≠ rhs
  rw [first,mid,last]
  cases rhs <;> decide

theorem affine_trivial_of_uniform {f : CNF Nat} (shape : UniformTernary f)
    (e : AffineEquation Nat) (small : e.vars.length ≤ 3)
    (explains : ∀ r ∈ AffineScopes.clauses e.vars e.rhs, Explained f r) : ∀ a, e.Holds a := by
  by_cases few : e.vars.toFinset.card < 3
  · exact fun a => equation_known_on_scope explains (compatible_few shape few a)
  · exfalso
    obtain ⟨vars,rhs⟩ := e
    have len : vars.length = 3 := by
      have upper := List.toFinset_card_le vars
      change vars.length ≤ 3 at small
      change ¬ vars.toFinset.card < 3 at few
      omega
    have distinct : vars.Nodup := by
      have same : vars.toFinset.card = vars.length := by
        have upper := List.toFinset_card_le vars
        change ¬ vars.toFinset.card < 3 at few
        omega
      have eq : ((vars : Multiset Nat).toFinset).card = (vars : Multiset Nat).card := same
      exact Multiset.toFinset_card_eq_card_iff_nodup.mp eq
    rcases vars with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> try simp at len
    have bound : (x::y::z::rest).length ≤ 3 := small
    simp only [List.length_cons] at bound
    have none : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    obtain ⟨a,localModel,fail⟩ := mixed_parity_fails shape distinct rhs
    exact fail (equation_known_on_scope explains localModel)

theorem uniform_closure_explained {f : CNF Nat} (shape : UniformTernary f)
    (extend : ExtendsSmall f) (i : Nat) : Subsumes f (atRound (prepare f) i) := by
  apply explained_atRound
  · intro q hq
    exact List.Nodup.of_map Prod.fst (shape q hq).2.1
  · intro r offered
    exact (mem_shortWords.mp offered).1
  · exact fun _ small good => certifies_explained_of_extendsSmall extend small good
  · exact affine_trivial_of_uniform shape

theorem uniform_reject_false {f : CNF Nat} (shape : UniformTernary f) (extend : ExtendsSmall f) :
    reject f = false := by
  have no : ([] : Clause Nat) ∉ f := fun h => by simpa using (shape [] h).1
  apply Bool.eq_false_iff.mpr
  intro yes
  exact no_empty_atRound no (uniform_closure_explained shape extend _) ((Probe.emptyRow_iff _).mp yes)

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.certifies_explained_of_extendsSmall
#print axioms CanonicalResidual.ConsequenceClosure.affine_trivial_of_uniform
#print axioms CanonicalResidual.ConsequenceClosure.uniform_reject_false
