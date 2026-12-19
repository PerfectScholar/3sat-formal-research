import ResidualTernarySharedGuard

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

theorem inspect_of_binary {q : Query} (valid : CheckedInput q.1.1) {b : Block} (hb : b ∈ q.1.1.2)
    (p : Bool) {g : Form} (short : Binary g) (exact' : ∀ a, g.eval a = true ↔ (seed q p).eval a = true ∧ Model b a) :
    (inspect q p b).isSome = true := by
  apply (inspect_iff_binary valid hb p).mpr
  refine ⟨Wide.projectPhase g (border q b),fun _ hr => (Wide.projectPhase_row hr).1,fun a => ?_⟩
  constructor
  · intro yes
    obtain ⟨t,base,same⟩ := (Wide.projectPhase_exact short _ a).mp yes
    exact ⟨t,((exact' t).mp base).1,((exact' t).mp base).2,same⟩
  · rintro ⟨t,base,good,same⟩
    exact (Wide.projectPhase_exact short _ a).mpr ⟨t,(exact' t).mpr ⟨base,good⟩,same⟩

theorem inspect_guard_literal {q : Query} (valid : CheckedInput q.1.1) {b : Block} (hb : b ∈ q.1.1.2)
    {r : Clause Nat} (width : r.length ≤ 3) (cover : q.2 ∈ r.map Prod.fst)
    (body : ∀ a, Model b a ↔ r.eval a = true) (p : Bool) : (inspect q p b).isSome = true := by
  let reduced := CNF.restrict ([r] : CNF Nat) q.2 p
  have short : Binary reduced := by
    intro c hc
    obtain ⟨r',hr',notOn,rfl⟩ := CNF.mem_restrict.mp hc
    rw [List.mem_singleton.mp hr'] at notOn ⊢
    obtain ⟨⟨v,z⟩,present,eq⟩ := List.mem_map.mp cover
    change v = q.2 at eq
    subst v
    have off : (q.2,!p) ∈ r := by cases p <;> cases z <;> simp_all
    have lt : (r.filter fun l => decide (l ≠ (q.2,!p))).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,off,by simp⟩
    omega
  apply inspect_of_binary valid hb p (g := seed q p ++ reduced)
    (fun c hc => (List.mem_append.mp hc).elim (seed_binary valid.1 p c) (short c))
  intro a
  rw [CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro base
  have fixed := (seed_exact q p a).mp base |>.1
  change CNF.eval a (CNF.restrict ([r] : CNF Nat) q.2 p) = true ↔ Model b a
  rw [CNF.eval_restrict_of_eq fixed,body]
  simp [CNF.eval_cons]

theorem inspect_private_literal {q : Query} (valid : CheckedInput q.1.1) {b : Block} (hb : b ∈ q.1.1.2)
    {r : Clause Nat} {l : Literal Nat} (member : l ∈ r) (private' : l.1 ∉ held q b)
    (body : ∀ a, Model b a ↔ r.eval a = true) (p : Bool) : (inspect q p b).isSome = true := by
  apply (inspect_iff_binary valid hb p).mpr
  refine ⟨Wide.projectPhase (seed q p) (border q b),fun _ hr => (Wide.projectPhase_row hr).1,fun a => ?_⟩
  constructor
  · intro yes
    obtain ⟨t,base,same⟩ := (Wide.projectPhase_exact (seed_binary valid.1 p) _ a).mp yes
    let new := Function.update t l.1 l.2
    have keep (v : Nat) (hne : v ≠ l.1) : new v = t v := Function.update_of_ne hne _ _
    have existing : (seed q p).eval new = true := (CNF.eval_congr fun v hv =>
      keep v (fun eq => private' (eq ▸ List.mem_append_left _ (seed_names q p hv)))).trans base
    have includes : r.eval new = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,member,by simp [new]⟩
    exact ⟨new,existing,(body new).mpr includes,fun v hv =>
      (keep v (fun eq => private' (eq ▸ (border_spec.mp hv).2))).trans (same v hv)⟩
  · rintro ⟨t,base,_,same⟩
    exact (Wide.projectPhase_exact (seed_binary valid.1 p) _ a).mpr ⟨t,base,same⟩

def guards (s : State) : Names := (s.1.distinctVars ++ bankNames s.2).dedup

def forGuard (s : State) (v : Nat) : Option Block := merge ((s,[]),v)

def pick (s : State) : Option Block := (guards s).findSome? (forGuard s)

theorem pick_ready {s : State} {v : Nat} (seen : v ∈ guards s)
    (all : ∀ p : Bool, ∀ b ∈ s.2, (inspect ((s,[]),v) p b).isSome = true) : (pick s).isSome = true := by
  cases h : pick s with
  | some => rfl
  | none =>
    have no := List.findSome?_eq_none_iff.mp h v seen
    have yes := (merge_ready ((s,[]),v)).mpr all
    change merge ((s,[]),v) = none at no
    simp [no] at yes

def solveBlock (b : Block) : Bool := TwoSAT.solve b.1 || TwoSAT.solve b.2

theorem solveBlock_exact {b : Block} (short : Binary b.1 ∧ Binary b.2) :
    solveBlock b = true ↔ ∃ a : Assignment, Model b a := by
  rw [solveBlock,Bool.or_eq_true,TwoSAT.solve_eq_true_iff_mem,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,mem_TwoSAT,
    and_iff_right short.1,and_iff_right short.2]
  simp only [CNF.Satisfiable,Model,exists_or]

theorem pick_exact {s : State} (valid : CheckedInput s) {b : Block} (found : pick s = some b) :
    solveBlock b = true ↔ ∃ a, Holds s a := by
  obtain ⟨v,_,step⟩ := List.exists_of_findSome?_eq_some found
  have e := solveBlock_exact (merge_binary valid step)
  rw [e]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨t,yes,_⟩ := (merge_exact valid step a).mp model
    exact ⟨t,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(merge_exact valid step a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

def attempt (f : Form) : Option Bool := (pick (prepare f)).map solveBlock

theorem attempt_exact (f : Form) {b : Bool} (ok : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  let s := prepare f
  cases h : pick s with
  | none =>
    have no : attempt f = none := by simp [attempt,show pick (prepare f) = none from h]
    simp [no] at ok
  | some g =>
    have out : solveBlock g = b := by simpa [attempt,show pick (prepare f) = some g from h] using ok
    rw [← out]
    exact (pick_exact (load_checked _) h).trans ((exists_congr (prepare_exact f)).trans (legalize_exact f))

def decideCNF (k cap : Nat) (f : Form) : Option Bool :=
  (attempt f).orElse fun _ => Batch.decideCNF k cap f

theorem decideCNF_exact (k cap : Nat) (f : Form) {b : Bool} (found : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact Batch.decideCNF_exact k cap f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact f h

theorem decideCNF_retains (k cap : Nat) (f : Form) {b : Bool}
    (found : Batch.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact f h).trans (Batch.decideCNF_exact k cap f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard
