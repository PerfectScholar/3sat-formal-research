import ResidualScopeGuardPrivateNative
import ResidualJointPivotImplication

/-! Pair compatibility and entailment are computed once and reused across triples. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComparable

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Block)
open GuardUnits (group group_spec background binary_append)
open GuardPrivate (allKeys)

abbrev Cell := Clause Nat × CNF Nat
abbrev Pair := Clause Nat × Clause Nat
abbrev Record := Pair × (Bool × Bool)

def context (b : Block) (k : Clause Nat) : CNF Nat := background b ++ group b k

def cells (b : Block) : List Cell := (allKeys b).map fun k => (k,context b k)

def record (a b : Cell) : Record :=
  let possible := TwoSAT.solve (a.2 ++ b.2)
  ((a.1,b.1),(possible,possible && !(JointPivot.implies (a.2,b.2) || JointPivot.implies (b.2,a.2))))

def table (xs : List Cell) : List Record := xs.flatMap fun a => xs.map (record a)

def loose (rs : List Record) : List Pair := (rs.filter fun r => r.2.2).map Prod.fst

def clauseRows (rs : List Record) : CNF Nat :=
  (rs.filter fun r => !r.2.1).map fun r => r.1.1 ++ r.1.2

def noTriangle (ks : CNF Nat) (es : List Pair) : Bool :=
  ks.all fun a => ks.all fun b => ks.all fun c =>
    !(es.contains (a,b) && es.contains (a,c) && es.contains (b,c))

def narrow (b : Block) : Bool := GuardGroups.guardNarrow (b.map Prod.snd)

def Implies (b : Block) (p q : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, (context b p).eval a = true → (context b q).eval a = true

def Compatible (b : Block) (p q : Clause Nat) : Prop :=
  (context b p ++ context b q).Satisfiable

theorem mem_allKeys {b : Block} {k : Clause Nat} :
    k ∈ allKeys b ↔ k = [] ∨ ∃ r ∈ b, r.1 = k := by
  simp only [allKeys,List.mem_cons,GuardComponents.keys_iff]
  by_cases h : k = [] <;> simp [h]

theorem context_binary {b : Block} (ok : narrow b = true) (k : Clause Nat) :
    GuardUnits.Binary (context b k) := by
  have short (j : Clause Nat) : GuardUnits.Binary (group b j) := by
    intro r seen
    obtain ⟨u,used,_,rfl⟩ := group_spec.mp seen
    exact (GuardGroups.guardNarrow_exact _).mp ok _ (List.mem_map_of_mem used)
  exact binary_append (short []) (short k)

private theorem possible_exact {b : Block} (ok : narrow b = true) (p q : Clause Nat) :
    TwoSAT.solve (context b p ++ context b q) = true ↔ Compatible b p q :=
  (TwoSAT.solve_eq_true_iff_mem _).trans (and_iff_right (binary_append (context_binary ok p) (context_binary ok q)))

private theorem table_mem {b : Block} {r : Record} :
    r ∈ table (cells b) ↔ ∃ p ∈ allKeys b, ∃ q ∈ allKeys b,
      record (p,context b p) (q,context b q) = r := by
  simp only [table,List.mem_flatMap,List.mem_map,cells]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨p,hp,q,hq,rfl⟩
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩

theorem loose_exact {b : Block} (ok : narrow b = true) (p q : Clause Nat) :
    (p,q) ∈ loose (table (cells b)) ↔
      p ∈ allKeys b ∧ q ∈ allKeys b ∧ Compatible b p q ∧ ¬ Implies b p q ∧ ¬ Implies b q p := by
  simp only [loose,List.mem_map,List.mem_filter,table_mem]
  have record_exact (u v : Clause Nat) :
      (record (u,context b u) (v,context b v)).2.2 = true ↔
        Compatible b u v ∧ ¬ Implies b u v ∧ ¬ Implies b v u := by
    have compares : (JointPivot.implies (context b u,context b v) ||
        JointPivot.implies (context b v,context b u)) = true ↔ Implies b u v ∨ Implies b v u := by
      rw [Bool.or_eq_true,JointPivot.implies_spec _ _ (context_binary ok u),
        JointPivot.implies_spec _ _ (context_binary ok v)]
      rfl
    simp only [record,Bool.and_eq_true,possible_exact ok,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,compares,not_or]
  constructor
  · rintro ⟨r,⟨⟨a,ha,c,hc,rfl⟩,tested⟩,pair⟩
    obtain ⟨rfl,rfl⟩ : a = p ∧ c = q := Prod.mk.inj pair
    exact ⟨ha,hc,(record_exact a c).mp tested⟩
  · rintro ⟨hp,hq,values⟩
    exact ⟨_,⟨⟨p,hp,q,hq,rfl⟩,(record_exact p q).mpr values⟩,rfl⟩

theorem clauses_exact {b : Block} (ok : narrow b = true) (x : Nat → Bool) :
    (clauseRows (table (cells b))).eval x = true ↔
      ∀ p ∈ allKeys b, ∀ q ∈ allKeys b, p.eval x = false → q.eval x = false → Compatible b p q := by
  have occurs (p q : Clause Nat) :
      Bool.not (record (p,context b p) (q,context b q)).2.1 = true ↔ ¬ Compatible b p q := by
    simp only [record,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,possible_exact ok]
  have row (p q : Clause Nat) : Clause.eval x (p++q) = (p.eval x || q.eval x) := by
    simp only [Clause.eval,List.any_append]
  constructor
  · intro good p hp q hq noP noQ
    by_contra failed
    have listed : p++q ∈ clauseRows (table (cells b)) := List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨table_mem.mpr ⟨p,hp,q,hq,rfl⟩,(occurs p q).mpr failed⟩,rfl⟩
    have yes := (CNF.eval_eq_true_iff ..).mp good _ listed
    simp [row,noP,noQ] at yes
  · intro pairs
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c found
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp found
    obtain ⟨origin,flag⟩ := List.mem_filter.mp listed
    obtain ⟨p,hp,q,hq,rfl⟩ := table_mem.mp origin
    have failed := (occurs p q).mp flag
    change Clause.eval x (p++q) = true
    rw [row]
    cases a : p.eval x <;> cases d : q.eval x <;> simp_all

theorem noTriangle_sound {b : Block} (ok : narrow b = true)
    (checked : noTriangle (allKeys b) (loose (table (cells b))) = true)
    {p q r : Clause Nat} (hp : p ∈ allKeys b) (hq : q ∈ allKeys b) (hr : r ∈ allKeys b)
    (pq : Compatible b p q) (pr : Compatible b p r) (qr : Compatible b q r) :
    Implies b p q ∨ Implies b q p ∨ Implies b p r ∨ Implies b r p ∨ Implies b q r ∨ Implies b r q := by
  classical
  by_contra! failed
  have a := List.contains_iff_mem.mpr ((loose_exact ok p q).mpr ⟨hp,hq,pq,failed.1,failed.2.1⟩)
  have d := List.contains_iff_mem.mpr ((loose_exact ok p r).mpr ⟨hp,hr,pr,failed.2.2.1,failed.2.2.2.1⟩)
  have e := List.contains_iff_mem.mpr ((loose_exact ok q r).mpr ⟨hq,hr,qr,failed.2.2.2.2.1,failed.2.2.2.2.2⟩)
  have triple := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked p hp) q hq) r hr
  simp only [a,d,e,Bool.and_self,Bool.not_true,Bool.false_eq_true] at triple

end CanonicalResidual.PinSummary.ExteriorScope.GuardComparable
