import ResidualRupTransfer
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

open KernelRup (Lit Row)

theorem Transfer.no_new_requirements_iff (x y : Transfer) :
    (∀ facts : Lit → Prop, (x.thenDo y).admits facts ↔ x.admits facts) ↔
      ∀ l ∈ y.need, l ∈ x.need ∨ l ∈ x.give := by
  constructor
  · intro stable
    have admitted := (stable (· ∈ x.need)).mpr (fun _ present => present)
    exact ((admits_thenDo ..).mp admitted).2
  · intro covered facts
    rw [admits_thenDo]
    refine ⟨And.left, fun first => ⟨first, ?_⟩⟩
    intro l needed
    exact (covered l needed).elim (fun prior => .inl (first l prior)) Or.inr

inductive FactQuery where
  | answer (result : Bool)
  | ask (l : Lit) (whenTrue whenFalse : FactQuery)

def FactQuery.run (facts : Lit → Bool) : FactQuery → Bool
  | .answer result => result
  | .ask l yes no => if facts l then run facts yes else run facts no

def FactQuery.yesPath : FactQuery → Row
  | .answer _ => []
  | .ask l yes _ => l :: yes.yesPath

def FactQuery.reads (facts : Lit → Bool) : FactQuery → Nat
  | .answer _ => 0
  | .ask l yes no => (if facts l then reads facts yes else reads facts no) + 1

theorem FactQuery.run_eq_allYes (tree : FactQuery) (facts : Lit → Bool)
    (agrees : ∀ l ∈ tree.yesPath, facts l = true) : tree.run facts = tree.run (fun _ => true) := by
  induction tree with
  | answer result => rfl
  | ask l yes _ ih _ =>
    have head := agrees l List.mem_cons_self
    have tail := ih (fun p hp => agrees p (List.mem_cons_of_mem l hp))
    simp [run, head, tail]

theorem FactQuery.reads_eq_yesPath (tree : FactQuery) (facts : Lit → Bool)
    (agrees : ∀ l ∈ tree.yesPath, facts l = true) : tree.reads facts = tree.yesPath.length := by
  induction tree with
  | answer result => rfl
  | ask l yes _ ih _ =>
    have head := agrees l List.mem_cons_self
    have tail := ih (fun p hp => agrees p (List.mem_cons_of_mem l hp))
    simp [reads, yesPath, head, tail]

def FactQuery.decides (tree : FactQuery) (t : Transfer) : Prop :=
  ∀ facts : Trie, tree.run (blockedAt facts) = true ↔ t.admits (fun l => blockedAt facts l = true)

theorem FactQuery.queried_of_needed {tree : FactQuery} {t : Transfer} (exact : tree.decides t) :
    t.need ⊆ tree.yesPath := by
  classical
  intro l needed
  by_contra missing
  let relevant := tree.yesPath ++ t.need
  let full := initial relevant
  let without := initial (relevant.filter (fun p => p != l))
  have fullAgrees : ∀ p ∈ tree.yesPath, blockedAt full p = true :=
    fun _ seen => initial_blocks.mpr (List.mem_append.mpr (.inl seen))
  have withoutAgrees : ∀ p ∈ tree.yesPath, blockedAt without p = true := by
    intro p seen
    have different : p ≠ l := fun e => missing (e ▸ seen)
    exact initial_blocks.mpr (List.mem_filter.mpr ⟨List.mem_append.mpr (.inl seen), bne_iff_ne.mpr different⟩)
  have fullAccepts := (exact full).mpr (fun _ seen => initial_blocks.mpr (List.mem_append.mpr (.inr seen)))
  have agrees := (run_eq_allYes tree _ withoutAgrees).trans (run_eq_allYes tree _ fullAgrees).symm
  have withoutAccepts := ((exact without).mp (agrees.trans fullAccepts)) l needed
  simp [without] at withoutAccepts

theorem FactQuery.query_lower_bound {tree : FactQuery} {t : Transfer} (exact : tree.decides t) :
    t.need.toFinset.card ≤ tree.yesPath.length := by
  have subset : t.need.toFinset ⊆ tree.yesPath.toFinset := by
    intro l needed
    exact List.mem_toFinset.mpr (queried_of_needed exact (List.mem_toFinset.mp needed))
  exact (Finset.card_le_card subset).trans (List.toFinset_card_le _)

theorem FactQuery.worst_case_reads {tree : FactQuery} {t : Transfer} (exact : tree.decides t) :
    ∃ facts : Trie, t.need.toFinset.card ≤ tree.reads (blockedAt facts) := by
  refine ⟨initial tree.yesPath, ?_⟩
  rw [reads_eq_yesPath _ _ (fun _ => initial_blocks.mpr)]
  exact query_lower_bound exact

def FactQuery.testAll : Row → FactQuery
  | [] => .answer true
  | l :: rest => .ask l (testAll rest) (.answer false)

theorem FactQuery.testAll_correct (row : Row) (facts : Lit → Bool) :
    (testAll row).run facts = true ↔ ∀ l ∈ row, facts l = true := by
  induction row with
  | nil => simp [testAll, run]
  | cons l rest ih =>
    by_cases equals : facts l = true <;> simp [testAll, run, equals, ih]

theorem FactQuery.testAll_reads (row : Row) (facts : Lit → Bool) :
    (testAll row).reads facts ≤ row.length := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    by_cases equals : facts l = true <;> simp [testAll, reads, equals, ih]

theorem FactQuery.query_lower_bound_attained (t : Transfer) :
    ∃ tree : FactQuery, tree.decides t ∧ ∀ facts : Trie, tree.reads (blockedAt facts) ≤ t.need.toFinset.card := by
  classical
  refine ⟨testAll t.need.toFinset.toList, ?_, ?_⟩
  · intro facts
    simpa [Transfer.admits] using testAll_correct t.need.toFinset.toList (blockedAt facts)
  · intro facts
    simpa using testAll_reads t.need.toFinset.toList (blockedAt facts)

theorem FactQuery.verify_query_lower_bound (tree : FactQuery) (conflict : Row) (hints : List (Row × Lit))
    (correct : ∀ facts : Trie, tree.run (blockedAt facts) = true ↔ verify facts conflict hints = true) :
    (Transfer.fold hints ⟨conflict, []⟩).need.toFinset.card ≤ tree.yesPath.length :=
  query_lower_bound (fun facts => (correct facts).trans (verify_eq_admits_fold facts conflict hints))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.FactQuery.query_lower_bound_attained
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.FactQuery.verify_query_lower_bound
