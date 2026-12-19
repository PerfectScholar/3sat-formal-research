import ResidualScopeGuardUnitCore

/-! Reuse the common background across every inside key, including pure inside rows. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardUnits

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Block Row Query splitRows accepts keys keys_iff)

abbrev Report := Bool × CNF Nat

def group (b : Block) (k : Clause Nat) : CNF Nat :=
  (b.filter fun r => r.1 == k).map Prod.snd

def background (b : Block) : CNF Nat := group b []

def reports (b : Block) (core : CNF Nat) : List Report :=
  (keys b).map fun k => inspect core (group b k) k

def finish (core : CNF Nat) (rs : List Report) : Option (CNF Nat) :=
  if rs.all Prod.fst then some (core ++ rs.flatMap Prod.snd) else none

def rewriteBlock (b : Block) : Option (CNF Nat) :=
  if GuardGroups.guardNarrow (b.map Prod.snd) then
    let core := background b
    finish core (reports b core)
  else none

def rewrite (q : Query) : Option (CNF Nat) := rewriteBlock (splitRows q)

theorem group_spec {b : Block} {k c : Clause Nat} : c ∈ group b k ↔ ∃ r ∈ b, r.1 = k ∧ r.2 = c := by
  simp only [group,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨r,⟨used,key⟩,rfl⟩
    exact ⟨r,used,key,rfl⟩
  · rintro ⟨r,used,key,eq⟩
    exact ⟨r,⟨used,key⟩,eq⟩

theorem grouped_eval (b : Block) (a : Nat → Bool) : accepts b a a ↔
    (background b).eval a = true ∧ ∀ k ∈ keys b, (k : Clause Nat).eval a = true ∨ (group b k).eval a = true := by
  constructor
  · intro yes
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c used
      obtain ⟨r,seen,empty,rfl⟩ := group_spec.mp used
      have rule := yes r seen
      rw [empty] at rule
      exact rule.resolve_left (by simp)
    · intro k _
      by_cases hit : k.eval a = true
      · exact Or.inl hit
      · apply Or.inr
        apply (CNF.eval_eq_true_iff ..).mpr
        intro c used
        obtain ⟨r,seen,key,rfl⟩ := group_spec.mp used
        have data := yes r seen
        rw [key] at data
        exact data.resolve_left hit
  · rintro ⟨base,relations⟩ r used
    by_cases empty : r.1 = []
    · exact Or.inr ((CNF.eval_eq_true_iff ..).mp base _ (group_spec.mpr ⟨r,used,empty,rfl⟩))
    · have key : r.1 ∈ keys b := keys_iff.mpr ⟨empty,r,used,rfl⟩
      exact (relations r.1 key).elim Or.inl (fun yes => Or.inr
        ((CNF.eval_eq_true_iff ..).mp yes _ (group_spec.mpr ⟨r,used,rfl,rfl⟩)))

private theorem group_binary {b : Block} (wide : GuardGroups.guardNarrow (b.map Prod.snd) = true)
    (k : Clause Nat) : Binary (group b k) := by
  intro c used
  obtain ⟨r,found,_,rfl⟩ := group_spec.mp used
  exact (GuardGroups.guardNarrow_exact _).mp wide _ (List.mem_map_of_mem found)

private theorem report_fits {b : Block} (checked : (reports b (background b)).all Prod.fst = true)
    {k : Clause Nat} (used : k ∈ keys b) : (inspect (background b) (group b k) k).1 = true :=
  List.all_eq_true.mp checked _ (List.mem_map_of_mem used)

private theorem output_eval (b : Block) (a : Nat → Bool)
    (wide : GuardGroups.guardNarrow (b.map Prod.snd) = true)
    (checks : (reports b (background b)).all Prod.fst = true) :
    (background b ++ (reports b (background b)).flatMap Prod.snd).eval a = true ↔ accepts b a a := by
  have bg : Binary (background b) := group_binary wide []
  have same (k : Clause Nat) (used : k ∈ keys b) (base : (background b).eval a = true) :=
    inspect_eval (binary_append bg (group_binary wide k)) (report_fits checks used) base
  rw [grouped_eval,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro base
  constructor
  · intro packed k used
    apply (same k used base).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r listed
    exact (CNF.eval_eq_true_iff ..).mp packed r
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem used,listed⟩)
  · intro formula
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r listed
    obtain ⟨report,used,generated⟩ := List.mem_flatMap.mp listed
    obtain ⟨k,found,rfl⟩ := List.mem_map.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((same k found base).mpr (formula k found)) r generated

theorem rewriteBlock_exact {b : Block} {f : CNF Nat} (success : rewriteBlock b = some f) (a : Nat → Bool) :
    f.eval a = true ↔ accepts b a a := by
  by_cases wide : GuardGroups.guardNarrow (b.map Prod.snd) = true
  · by_cases checks : (reports b (background b)).all Prod.fst = true
    · have eq : background b ++ (reports b (background b)).flatMap Prod.snd = f :=
        by simpa [rewriteBlock,finish,wide,checks] using success
      rw [← eq]
      exact output_eval b a wide checks
    · simp [rewriteBlock,finish,wide,checks] at success
  · simp [rewriteBlock,wide] at success

theorem rewrite_exact {q : Query} {f : CNF Nat} (success : rewrite q = some f) (a : Nat → Bool) :
    f.eval a = q.1.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [rewriteBlock_exact success]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rw [GuardGroups.row_eval q.2,Bool.or_eq_true]
    exact model _ (List.mem_map_of_mem used)
  · intro model p seen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    have yes := (CNF.eval_eq_true_iff ..).mp model r used
    rwa [GuardGroups.row_eval q.2,Bool.or_eq_true] at yes

theorem rewrite_sat {q : Query} {f : CNF Nat} (success : rewrite q = some f) :
    f.Satisfiable ↔ q.1.Satisfiable := by simp only [CNF.Satisfiable,rewrite_exact success]

theorem rewrite_preserves_projection {q : Query} {f : CNF Nat} (success : rewrite q = some f) (x : Nat → Bool) :
    (∃ a, f.eval (blend q.2 x a) = true) ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  simp only [rewrite_exact success]

def run (q : Query) : Option Bool :=
  ((rewrite q).bind GuardGroups.finishBinary).orElse (fun _ => GuardComponents.run q)

theorem run_exact {q : Query} {answer : Bool} (returned : run q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  cases result : (rewrite q).bind GuardGroups.finishBinary with
  | none => exact GuardComponents.run_exact (by simpa [run,result] using returned)
  | some yes =>
    have eq : yes = answer := by simpa [run,result] using returned
    obtain ⟨f,rewritten,decided⟩ := Option.bind_eq_some_iff.mp result
    rw [← eq]
    exact (GuardGroups.finishBinary_exact decided).trans (rewrite_sat rewritten)

end CanonicalResidual.PinSummary.ExteriorScope.GuardUnits
