import ResidualBinarySubclause
import ResidualWidthThreeNative

namespace CanonicalResidual.PhaseSubclause

open Cslib.Logic.PL
open BinarySubclause (Entails entailment_has_binary_subclause)
open BoundedPivot (Input)
open WidthThreeProjection (short)

def table (ls : List (Literal Nat)) (f : CNF Nat) : CNF Nat :=
  (ConsequenceClosure.shortWords ls 2).filter fun q => JointPivot.implies (f,[q])

theorem table_spec {ls : List (Literal Nat)} {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 2) {q : Clause Nat} :
    q ∈ table ls f ↔ q.length ≤ 2 ∧ q ⊆ ls ∧ Entails f q := by
  rw [table,List.mem_filter,ConsequenceClosure.mem_shortWords,JointPivot.implies_spec _ _ wide]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Entails,and_assoc]

def witnesses (t : CNF Nat) (r : Clause Nat) : Bool := t.any fun q => WidthThreeProjection.subsumes (q,r)

theorem witnesses_spec {ls : List (Literal Nat)} {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 2)
    {r : Clause Nat} (labels : r ⊆ ls) : witnesses (table ls f) r = true ↔ Entails f r := by
  simp only [witnesses,List.any_eq_true,WidthThreeProjection.subsumes_exact,table_spec wide]
  refine ⟨?_,?_⟩
  · rintro ⟨q,⟨width,_,conseq⟩,sub⟩
    exact (entailment_has_binary_subclause wide r).mpr ⟨q,width,sub,conseq⟩
  · intro conseq
    obtain ⟨q,width,sub,h⟩ := (entailment_has_binary_subclause wide r).mp conseq
    exact ⟨q,⟨width,fun _ hl => labels (sub hl),h⟩,sub⟩

theorem shared_subclause {ls : List (Literal Nat)} {a b : CNF Nat} (aa : ∀ r ∈ a, r.length ≤ 2)
    (bb : ∀ r ∈ b, r.length ≤ 2) {r : Clause Nat} (scope : r ⊆ ls) :
    (∃ q : Clause Nat, q.length ≤ 3 ∧ q ⊆ r ∧ Entails a q ∧ Entails b q) ↔
    ∃ u ∈ table ls a, ∃ v ∈ table ls b, u ⊆ r ∧ v ⊆ r ∧ (u ++ v).dedup.length ≤ 3 := by
  constructor
  · rintro ⟨q,small,sub,first,second⟩
    obtain ⟨u,ul,us,ue⟩ := (entailment_has_binary_subclause aa q).mp first
    obtain ⟨v,vl,vs,ve⟩ := (entailment_has_binary_subclause bb q).mp second
    have le : (u ++ v).dedup ⊆ q := by
      intro l hl
      exact (List.mem_append.mp (List.mem_dedup.mp hl)).elim (us ·) (vs ·)
    exact ⟨u,(table_spec aa).mpr ⟨ul,fun _ h => scope (sub (us h)),ue⟩,
      v,(table_spec bb).mpr ⟨vl,fun _ h => scope (sub (vs h)),ve⟩,
      (fun _ h => sub (us h)),(fun _ h => sub (vs h)),
      ((List.nodup_dedup _).length_le_of_subset le).trans small⟩
  · rintro ⟨u,hu,v,hv,us,vs,width⟩
    let q := (u ++ v).dedup
    refine ⟨q,width,?_,?_,?_⟩
    · intro l hl
      exact (List.mem_append.mp (List.mem_dedup.mp hl)).elim (us ·) (vs ·)
    · intro aVal model
      obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp (((table_spec aa).mp hu).2.2 aVal model)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr (List.mem_append_left _ hl),good⟩
    · intro bVal model
      obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp (((table_spec bb).mp hv).2.2 bVal model)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr (List.mem_append_right _ hl),good⟩

theorem table_tests (ls : List (Literal Nat)) :
    (ConsequenceClosure.shortWords ls 2).length = 1 + ls.length + ls.length^2 := by
  rw [ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ]
  simp only [ConsequenceClosure.shortWords,List.length_singleton,Nat.mul_one,pow_two,Nat.mul_add,Nat.add_assoc]

abbrev Tables := CNF Nat × CNF Nat

def alphabet (g : CNF Nat) : List (Literal Nat) := (g.filter (fun r => !short r)).flatten.dedup

def signatures (p : Input × CNF Nat) : Tables :=
  let ls := alphabet p.2
  let fs := ContextualBinaryPivot.phases p.1
  (table ls (fs.headD []),table ls (fs.tail.headD []))

def removeLiteral (r : Clause Nat) (l : Literal Nat) : Clause Nat := r.filter (· != l)

def canRemove (t : Tables) (r : Clause Nat) (l : Literal Nat) : Bool :=
  let q := removeLiteral r l
  short q && (witnesses t.1 q && witnesses t.2 q)

def shorten (t : Tables) (r : Clause Nat) : Clause Nat :=
  if short r then r else (r.find? (canRemove t r)).elim r (removeLiteral r)

theorem remove_subset (r : Clause Nat) (l : Literal Nat) : removeLiteral r l ⊆ r :=
  fun _ hm => (List.mem_filter.mp hm).1

theorem shorten_subset (t : Tables) (r : Clause Nat) : shorten t r ⊆ r := by
  by_cases small : short r = true
  · simp [shorten,small]
  · cases h : r.find? (canRemove t r) with
    | none => simp [shorten,small,h]
    | some l => simpa [shorten,small,h] using remove_subset r l

private theorem phase_binary {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (b : Bool) :
    ∀ r ∈ ContextualBinaryPivot.withFrame p b, r.length ≤ 2 :=
  ContextualBinaryPivot.phases_binary wide _ (by cases b <;> simp [ContextualBinaryPivot.phases])

theorem canRemove_exact {p : Input} (wide : ∀ z ∈ p.1, z.length ≤ 3) {g : CNF Nat} {r : Clause Nat}
    (scope : r ⊆ alphabet g) (l : Literal Nat) :
    canRemove (signatures (p,g)) r l = true ↔
      (removeLiteral r l).length ≤ 3 ∧
      Entails (ContextualBinaryPivot.withFrame p false) (removeLiteral r l) ∧
      Entails (ContextualBinaryPivot.withFrame p true) (removeLiteral r l) := by
  simp only [canRemove,short,decide_eq_true_eq,Bool.and_eq_true,signatures,ContextualBinaryPivot.phases,
    List.headD_cons,List.tail_cons]
  have labels : removeLiteral r l ⊆ alphabet g := fun _ h => scope (remove_subset r l h)
  rw [witnesses_spec (phase_binary wide false) labels,witnesses_spec (phase_binary wide true) labels]

theorem shorten_complete {p : Input} (wide : ∀ z ∈ p.1, z.length ≤ 3) {g : CNF Nat} {r : Clause Nat}
    (scope : r ⊆ alphabet g) (uniq : r.Nodup) (four : r.length = 4) :
    (shorten (signatures (p,g)) r).length ≤ 3 ↔ ∃ q : Clause Nat, q.length ≤ 3 ∧ q ⊆ r ∧
      Entails (ContextualBinaryPivot.withFrame p false) q ∧ Entails (ContextualBinaryPivot.withFrame p true) q := by
  have wideRow : short r = false := by simp [short,four]
  constructor
  · intro accepted
    cases h : r.find? (canRemove (signatures (p,g)) r) with
    | none => simp [shorten,wideRow,h,four] at accepted
    | some l =>
      obtain ⟨sz,left,right⟩ := (canRemove_exact wide scope l).mp (List.find?_some h)
      exact ⟨removeLiteral r l,sz,remove_subset r l,left,right⟩
  · rintro ⟨q,sz,sub,left,right⟩
    have omitted : ∃ l ∈ r, l ∉ q := by
      classical
      by_contra no
      have le : r.length ≤ q.length := uniq.length_le_of_subset (fun l hl => by
        by_contra noHit
        exact no ⟨l,hl,noHit⟩)
      omega
    obtain ⟨l,hl,absent⟩ := omitted
    have qsub : q ⊆ removeLiteral r l := by
      intro x hx
      exact List.mem_filter.mpr ⟨sub hx,by
        have different : x ≠ l := fun same => absent (same ▸ hx)
        simpa using different⟩
    have strict : (removeLiteral r l).length < r.length := by
      have listed : (removeLiteral r l).Sublist r := List.filter_sublist
      apply listed.length_le.lt_of_ne
      intro eq
      have found : l ∈ removeLiteral r l := (listed.eq_of_length eq).symm ▸ hl
      simpa [removeLiteral] using (List.mem_filter.mp found).2
    have lift {f : CNF Nat} (ent : Entails f q) : Entails f (removeLiteral r l) := by
      intro a yes
      obtain ⟨x,hx,ok⟩ := (Clause.eval_eq_true_iff ..).mp (ent a yes)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨x,qsub hx,ok⟩
    have valid := (canRemove_exact wide scope l).mpr ⟨by omega,lift left,lift right⟩
    cases h : r.find? (canRemove (signatures (p,g)) r) with
    | none => exact ((List.find?_eq_none.mp h l hl) valid).elim
    | some x =>
      simpa [shorten,wideRow,h] using ((canRemove_exact wide scope x).mp (List.find?_some h)).1

end CanonicalResidual.PhaseSubclause

#print axioms CanonicalResidual.PhaseSubclause.shared_subclause
#print axioms CanonicalResidual.PhaseSubclause.shorten_complete
