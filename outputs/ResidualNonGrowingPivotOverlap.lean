import ResidualNonGrowingPivotFixedPoint

namespace CanonicalResidual.NonGrowingPivot.Overlap

open Cslib.Logic.PL
open PropagationRepair (opposite)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1350000

abbrev Lit := Literal Nat
abbrev Anchor := Lit × (Lit × Lit)
abbrev Alias := Lit × Lit
abbrev Candidate := CNF Nat × Clause Nat

def mirrored (x y z : Lit) : CNF Nat := [[x,y,z],[opposite x,opposite y,opposite z]]
def common (t : Anchor) : CNF Nat := mirrored t.1 t.2.1 t.2.2
def other (t : Anchor) (l : Lit) : CNF Nat :=
  mirrored t.1 t.2.1 l ++ mirrored t.1 t.2.2 l ++ mirrored t.2.1 t.2.2 l
def packet (t : Anchor) (l : Lit) : CNF Nat := common t ++ other t l

def weight (b : Bool) : Nat := if b then 1 else 0

private theorem opposite_eval (a : Nat → Bool) (l : Lit) :
    (opposite l).eval a = !l.eval a := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h]

theorem packet_count (t : Anchor) (l : Lit) (a : Nat → Bool) :
    (packet t l).eval a = true ↔
      weight (t.1.eval a) + weight (t.2.1.eval a) + weight (t.2.2.eval a) +
        weight (l.eval a) = 2 := by
  cases e0 : t.1.eval a <;> cases e1 : t.2.1.eval a <;>
    cases e2 : t.2.2.eval a <;> cases e3 : l.eval a <;>
    simp [packet,common,other,mirrored,CNF.eval_cons,Clause.eval_cons,
      opposite_eval,e0,e1,e2,e3,weight]

theorem overlap_forces {t : Anchor} {x y : Lit} {a : Nat → Bool}
    (left : (packet t x).eval a = true) (right : (packet t y).eval a = true) :
    x.eval a = y.eval a := by
  have lhs := (packet_count t x a).mp left
  have rhs := (packet_count t y a).mp right
  have eq : weight (x.eval a) = weight (y.eval a) := by omega
  cases hx : x.eval a <;> cases hy : y.eval a <;> simp_all [weight]

/-- Clause existence is invariant under literal order and repeated occurrences. -/
def sameLiterals (r q : Clause Nat) : Bool := r.all q.contains && q.all r.contains

def covered (f template : CNF Nat) : Bool :=
  template.all fun r => f.any fun q => sameLiterals r q

theorem covered_row {f template : CNF Nat} (h : covered f template = true)
    {r : Clause Nat} (hr : r ∈ template) : ∃ q ∈ f, ∀ l, l ∈ q ↔ l ∈ r := by
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
  obtain ⟨rq,qr⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨q,hq,fun l => ⟨fun hl => List.contains_iff_mem.mp (List.all_eq_true.mp qr l hl),
    fun hl => List.contains_iff_mem.mp (List.all_eq_true.mp rq l hl)⟩⟩

theorem covered_exact {f template : CNF Nat} (h : covered f template = true)
    {a : Nat → Bool} (mod : f.eval a = true) : template.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,hq,eq⟩ := covered_row h hr
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp mod q hq)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(eq l).mp hl,yes⟩

def anchor (r : Clause Nat) : Anchor :=
  (r.headD (0,false),r.tail.headD (0,false),r.tail.tail.headD (0,false))

def fresh (t : Anchor) (l : Lit) : Bool :=
  l.1 != t.1.1 && l.1 != t.2.1.1 && l.1 != t.2.2.1

def tailTest (p : (CNF Nat × Anchor) × Lit) : Bool :=
  fresh p.1.2 p.2 && covered p.1.1 (other p.1.2 p.2)

def tails (p : CNF Nat × Anchor) : List Lit :=
  p.1.flatten.dedup.filter fun l => tailTest (p,l)

def baseTest (p : Candidate) : Bool :=
  (p.2.length == 3) && covered p.1 (common (anchor p.2))

def firstTwo (xs : List Lit) : Option Alias :=
  if 2 ≤ xs.length then some (xs.headD (0,false),xs.tail.headD (0,false)) else none

def offer (p : Candidate) : Option Alias :=
  if baseTest p then firstTwo (tails (p.1,anchor p.2)) else none

def pick (f : CNF Nat) : Option Alias := f.findSome? fun r => offer (f,r)

private theorem firstTwo_spec {xs : List Lit} (unique : xs.Nodup) {p : Alias}
    (found : firstTwo xs = some p) : p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≠ p.2 := by
  cases xs with
  | nil => simp [firstTwo] at found
  | cons x rest =>
    cases rest with
    | nil => simp [firstTwo] at found
    | cons y rest =>
      have same : (x,y) = p := by simpa [firstTwo] using found
      rw [← same]
      have diff : x ≠ y := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
      exact ⟨by simp,by simp,diff⟩

theorem pick_spec {f : CNF Nat} {p : Alias} (h : pick f = some p) :
    p.1 ≠ p.2 ∧ ∃ t : Anchor, covered f (packet t p.1) = true ∧
      covered f (packet t p.2) = true := by
  obtain ⟨r,_,got⟩ := List.exists_of_findSome?_eq_some h
  by_cases pass : baseTest (f,r) = true
  · have shared := (Bool.and_eq_true_iff.mp pass).2
    have pair : firstTwo (tails (f,anchor r)) = some p := by simpa [offer,pass] using got
    obtain ⟨x,y,ne⟩ := firstTwo_spec ((List.nodup_dedup _).filter _) pair
    refine ⟨ne,anchor r,?_,?_⟩
    · rw [covered,packet,List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨shared,(Bool.and_eq_true_iff.mp (List.mem_filter.mp x).2).2⟩
    · rw [covered,packet,List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨shared,(Bool.and_eq_true_iff.mp (List.mem_filter.mp y).2).2⟩
  · simp [offer,pass] at got

theorem pick_forces {f : CNF Nat} {p : Alias} (h : pick f = some p) {a : Nat → Bool}
    (mod : f.eval a = true) : p.1.eval a = p.2.eval a := by
  obtain ⟨_,t,left,right⟩ := pick_spec h
  exact overlap_forces (covered_exact left mod) (covered_exact right mod)

def substitute (p : Alias) (v : Nat) : Nat × Bool :=
  if v == p.2.1 then (p.1.1,p.1.2 ^^ p.2.2) else (v,false)

def relabel (p : Alias) (f : CNF Nat) : CNF Nat :=
  f.map fun r => r.map (SignedPropagationSubstitution.rename (substitute p))

def contract (f : CNF Nat) (p : Alias) : CNF Nat :=
  if p.1.1 == p.2.1 then [[]] else normalize (relabel p f)

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f (contract f)

private theorem restore_off (p : Alias) (a : Nat → Bool) {v : Nat} (away : v ≠ p.2.1) :
    SignedPropagationSubstitution.restore (substitute p) a v = a v := by simp [SignedPropagationSubstitution.restore,substitute,signedValue,away]

private theorem restore_on (p : Alias) (a : Nat → Bool) :
    SignedPropagationSubstitution.restore (substitute p) a p.2.1 = signedValue (a p.1.1) (p.1.2 ^^ p.2.2) := by
  simp [SignedPropagationSubstitution.restore,substitute]

private theorem forced_value {p : Alias} {a : Nat → Bool}
    (h : p.1.eval a = p.2.eval a) :
    a p.2.1 = signedValue (a p.1.1) (p.1.2 ^^ p.2.2) := by
  cases lx : p.1.2 <;> cases ly : p.2.2 <;>
    cases ax : a p.1.1 <;> cases ay : a p.2.1 <;>
    simp_all [Literal.eval,signedValue]

private theorem contradictory {p : Alias} (ne : p.1 ≠ p.2) (same : p.1.1 = p.2.1)
    (a : Nat → Bool) : p.1.eval a ≠ p.2.eval a := by
  have signs : p.1.2 ≠ p.2.2 := fun eq => ne (Prod.ext same eq)
  cases l : p.1.2 <;> cases r : p.2.2 <;>
    cases value : a p.2.1 <;> simp_all [Literal.eval]

private theorem relabel_eval (p : Alias) (f : CNF Nat) (a : Nat → Bool) :
    (relabel p f).eval a = f.eval (SignedPropagationSubstitution.restore (substitute p) a) := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    simp only [relabel,List.map_cons,CNF.eval_cons,SignedPropagationSubstitution.eval_rename_clause]
    rw [← ih]
    rfl

theorem contract_exact {f : CNF Nat} {p : Alias} (h : pick f = some p) (a : Nat → Bool) :
    (contract f p).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ≠ p.2.1,b v = a v) ∧ f.eval b = true := by
  by_cases same : p.1.1 = p.2.1
  · have unsat (b : Nat → Bool) (mod : f.eval b = true) : False :=
      contradictory (pick_spec h).1 same b (pick_forces h mod)
    simp only [contract,same,beq_self_eq_true,ite_true]
    constructor
    · intro bad
      exact Bool.noConfusion bad
    · rintro ⟨b,_,mod⟩
      exact (unsat b mod).elim
  · have contractEq : contract f p = normalize (relabel p f) := by simp [contract,same]
    rw [contractEq,normalize_exact,relabel_eval]
    constructor
    · intro mod
      exact ⟨SignedPropagationSubstitution.restore (substitute p) a,fun _ => restore_off p a,mod⟩
    · rintro ⟨b,agrees,mod⟩
      have agreesAll : SignedPropagationSubstitution.restore (substitute p) a = b := by
        funext v
        by_cases atTail : v = p.2.1
        · subst v
          rw [restore_on,← agrees _ same,← forced_value (pick_forces h mod)]
        · rw [restore_off p a atTail,agrees _ atTail]
      simpa [agreesAll] using mod

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases found : pick f with
  | none => simp [step,found]
  | some p =>
    simp only [step,found,Option.elim_some,CNF.Satisfiable]
    exact ⟨fun ⟨a,mod⟩ => let ⟨b,_,yes⟩ := (contract_exact found a).mp mod; ⟨b,yes⟩,
      fun ⟨a,introd⟩ => ⟨a,(contract_exact found a).mpr ⟨a,fun _ _ => rfl,introd⟩⟩⟩

end CanonicalResidual.NonGrowingPivot.Overlap
