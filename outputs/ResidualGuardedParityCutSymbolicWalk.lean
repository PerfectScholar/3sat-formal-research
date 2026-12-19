import ResidualGuardedParityCutSymbolic

/-! Repeated narrow-board projection implements an exact symbolic cut update. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Board)
open AffineWidthTwo (Narrow)
open Cofactor (Assignment AgreesOutside)

def walk (ns : List Nat) : Summary → List Nat → Option Summary
  | s, [] => some s
  | s, v::vs => (step ns s v).bind fun out => walk ns out vs

theorem walk_total {ns : List Nat} {s : Summary} (distinct : ns.Nodup)
    (ok : Board ns s.1) (width : Narrow s.1) (vs : List Nat) : (walk ns s vs).isSome = true := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    have available := step_total distinct ok width v
    cases h : step ns s v with
    | none => simp [h] at available
    | some mid =>
      have shape := step_board distinct ok width h
      simpa only [walk,h,Option.bind_some] using ih shape.1 shape.2.1

private theorem forget_cons (P : Assignment → Prop) (v : Nat) (rest : List Nat) (a : Assignment) :
    (∃ b : Assignment, AgreesOutside rest b a ∧ ∃ value : Bool, P (Function.update b v value)) ↔
      ∃ b : Assignment, AgreesOutside (v::rest) b a ∧ P b := by
  constructor
  · rintro ⟨b,agree,value,ok⟩
    refine ⟨Function.update b v value,fun x hx => ?_,ok⟩
    have neither : x ≠ v ∧ x ∉ rest := by simpa using hx
    exact (Function.update_of_ne neither.1 value b).trans (agree x neither.2)
  · rintro ⟨b,agree,ok⟩
    let t := Function.update b v (a v)
    have same : Function.update t v (b v) = b := by
      funext w
      by_cases h : w = v <;> simp [t,h,Function.update_of_ne]
    refine ⟨t,fun x hx => ?_,b v,same.symm ▸ ok⟩
    by_cases eq : x = v
    · subst x
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne eq _ _).trans (agree x (by simpa [eq] using hx))

theorem walk_exact {ns : List Nat} {s out : Summary} {vs : List Nat} (distinct : ns.Nodup)
    (ok : Board ns s.1) (width : Narrow s.1) (hit : walk ns s vs = some out) (a : Assignment) :
    Holds out a ↔ ∃ b : Assignment, AgreesOutside vs b a ∧ Holds s b := by
  induction vs generalizing s with
  | nil =>
    obtain rfl := Option.some.inj hit
    exact ⟨fun hold => ⟨a,fun _ _ => rfl,hold⟩,fun ⟨b,agree,hold⟩ =>
      (show b = a from funext fun v => agree v (by simp)) ▸ hold⟩
  | cons v rest ih =>
    cases h : step ns s v with
    | none => simp [walk,h] at hit
    | some mid =>
      have shape := step_board distinct ok width h
      rw [ih shape.1 shape.2.1 (by simpa only [walk,h,Option.bind_some] using hit)]
      simp only [step_exact distinct ok h]
      exact forget_cons (Holds s) v rest a

theorem walk_single_clause_count {ns : List Nat} {s out : Summary} {vs : List Nat}
    (one : s.2.length ≤ 1) (hit : walk ns s vs = some out) : out.2.length ≤ 1 := by
  induction vs generalizing s with
  | nil => obtain rfl := Option.some.inj hit; exact one
  | cons v rest ih =>
    cases h : step ns s v with
    | none => simp [walk,h] at hit
    | some mid =>
      exact ih (single_clause_count one h) (by simpa only [walk,h,Option.bind_some] using hit)

def departing (past future : CNF Nat) (c : Clause Nat) : Finset Nat :=
  (shared past (c :: future) ∪ scope [c]) \ shared (past ++ [c]) future

def departingNames (past future : CNF Nat) (c : Clause Nat) : List Nat :=
  ((past ++ [c] : CNF Nat).distinctVars).filter fun v => decide (v ∈ departing past future c)

theorem mem_departingNames {past future : CNF Nat} {c : Clause Nat} {v : Nat} :
    v ∈ departingNames past future c ↔ v ∈ departing past future c := by
  simp only [departingNames,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply CNF.mem_distinctVars.mpr
  apply List.mem_toFinset.mp
  change v ∈ scope (past ++ [c])
  rw [scope_append]
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h).1 with old | here
  · exact Finset.mem_union_left _ (Finset.mem_inter.mp old).1
  · exact Finset.mem_union_right _ here

def ingest (ns : List Nat) (s : Summary) (past future : CNF Nat) (c : Clause Nat) : Option Summary :=
  walk ns (s.1,s.2 ++ [c]) (departingNames past future c)

theorem ingest_exact {ns : List Nat} {s out : Summary} (past future : CNF Nat) (c : Clause Nat)
    (distinct : ns.Nodup) (ok : Board ns s.1) (width : Narrow s.1)
    (current : ∀ a, Holds s a ↔ Trace past (shared past (c :: future)) a)
    (hit : ingest ns s past future c = some out) (a : Assignment) :
    Holds out a ↔ Trace (past ++ [c]) (shared (past ++ [c]) future) a := by
  let old := shared past (c :: future)
  let joint := old ∪ scope [c]
  let next := shared (past ++ [c]) future
  rw [walk_exact distinct (s := (s.1,s.2 ++ [c])) ok width hit,advance]
  have accepts (b : Assignment) :
      Holds (s.1,s.2 ++ [c]) b ↔ Trace past old b ∧ CNF.eval b [c] = true := by
    simp only [Holds,CNF.eval_append,Bool.and_eq_true]
    rw [← and_assoc]
    exact (current b).and Iff.rfl
  constructor
  · rintro ⟨b,agree,valid⟩
    refine ⟨b,fun v hv => agree v (fun h => ?_), (accepts b).mp valid⟩
    exact (Finset.mem_sdiff.mp (mem_departingNames.mp h)).2 hv
  · rintro ⟨b,agree,⟨model,prev,okModel⟩,okClause⟩
    let w := splice joint b a
    have keep : Agree joint w b := fun x hx => by simp [w,splice,hx]
    refine ⟨w,fun x hx => ?_,(accepts w).mpr ⟨⟨model,fun x hx => ?_,okModel⟩,?_⟩⟩
    · by_cases h : x ∈ joint
      · have hn : x ∈ next := by
          by_contra hn
          exact hx (mem_departingNames.mpr (Finset.mem_sdiff.mpr ⟨h,hn⟩))
        exact (keep x h).trans (agree x hn)
      · simp [w,splice,h]
    · exact (prev x hx).trans (keep x (Finset.mem_union_left _ hx)).symm
    · rw [eval_eq_of_agree [c] (fun x hx => keep x (Finset.mem_union_right _ hx))]
      exact okClause

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.walk_total
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.walk_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.walk_single_clause_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.ingest_exact
