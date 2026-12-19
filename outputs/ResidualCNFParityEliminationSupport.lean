import ResidualCNFParityEliminationLiveNative
import Mathlib.Data.Finset.SymmDiff

/-! Compile descending XOR definitions into sets of free inputs by cancellation. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)
open scoped BigOperators symmDiff

def supportXor (left right : List Nat) : List Nat :=
  left.filter (fun v => !right.contains v) ++ right.filter (fun v => !left.contains v)

theorem supportXor_nodup {left right : List Nat} (l : left.Nodup) (r : right.Nodup) :
    (supportXor left right).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨l.filter _,r.filter _,?_⟩
  intro x hx y hy eq
  subst y
  have leftHit : x ∈ left := (List.mem_filter.mp hx).1
  have leftMiss := (List.mem_filter.mp hy).2
  simp [leftHit] at leftMiss

theorem supportXor_subset {left right names : List Nat} (l : left ⊆ names) (r : right ⊆ names) :
    supportXor left right ⊆ names := by
  intro v used
  rcases List.mem_append.mp used with fromLeft | fromRight
  · exact l (List.mem_filter.mp fromLeft).1
  · exact r (List.mem_filter.mp fromRight).1

theorem supportXor_finset (left right : List Nat) :
    (supportXor left right).toFinset = left.toFinset ∆ right.toFinset := by
  ext v
  simp [supportXor,Finset.mem_symmDiff]

def evalSupport (support : List Nat) (a : Assignment) : Bool := (support.map a).sum

private theorem sum_symmDiff_bool (left right : Finset Nat) (a : Assignment) :
    (∑ v ∈ left ∆ right, a v) = ((∑ v ∈ left, a v) ^^ (∑ v ∈ right, a v)) := by
  have lx : left \ (left ∩ right) = left \ right := by ext v; simp
  have rx : right \ (left ∩ right) = right \ left := by ext v; simp
  have hl := Finset.sum_sdiff (f := a) (Finset.inter_subset_left : left ∩ right ⊆ left)
  have hr := Finset.sum_sdiff (f := a) (Finset.inter_subset_right : left ∩ right ⊆ right)
  rw [lx] at hl
  rw [rx] at hr
  have disjoint : Disjoint (left \ right) (right \ left) := by
    apply Finset.disjoint_left.mpr
    intro v inLeft inRight
    exact (Finset.mem_sdiff.mp inLeft).2 (Finset.mem_sdiff.mp inRight).1
  rw [Finset.symmDiff_def,Finset.sum_union disjoint,← hl,← hr]
  simp only [Bool.add_eq_xor]
  generalize (∑ v ∈ left \ right, a v) = x
  generalize (∑ v ∈ right \ left, a v) = y
  generalize (∑ v ∈ left ∩ right, a v) = z
  cases x <;> cases y <;> cases z <;> decide

theorem evalSupport_xor {left right : List Nat} (l : left.Nodup) (r : right.Nodup) (a : Assignment) :
    evalSupport (supportXor left right) a = (evalSupport left a ^^ evalSupport right a) := by
  simp only [evalSupport,← List.sum_toFinset a (supportXor_nodup l r),← List.sum_toFinset a l,
    ← List.sum_toFinset a r,supportXor_finset]
  exact sum_symmDiff_bool _ _ _

abbrev SupportTable := List (Nat × List Nat)

def supportAt (table : SupportTable) (v : Nat) : List Nat :=
  (table.find? fun row => row.1 == v).elim [v] Prod.snd

def supportStep (table : SupportTable) (d : Binding) : SupportTable :=
  (d.1,supportXor (supportAt table d.2.1) (supportAt table d.2.2)) :: table

def forwardOrder (defs : List Binding) : List Binding := (reverseOrder defs).reverse

def compileSupports (defs : List Binding) : SupportTable := (forwardOrder defs).foldl supportStep []

@[simp] theorem supportAt_step_same (table : SupportTable) (d : Binding) :
    supportAt (supportStep table d) d.1 = supportXor (supportAt table d.2.1) (supportAt table d.2.2) := by
  simp [supportAt,supportStep]

theorem supportAt_step_other (table : SupportTable) (d : Binding) {v : Nat} (different : v ≠ d.1) :
    supportAt (supportStep table d) v = supportAt table v := by
  simp [supportAt,supportStep,Ne.symm different]

def DistinctSupports (table : SupportTable) : Prop := ∀ v, (supportAt table v).Nodup

theorem supportStep_distinct {table : SupportTable} (d : Binding) (old : DistinctSupports table) :
    DistinctSupports (supportStep table d) := by
  intro v
  by_cases same : v = d.1
  · subst v
    rw [supportAt_step_same]
    exact supportXor_nodup (old _) (old _)
  · rw [supportAt_step_other table d same]
    exact old v

theorem fold_distinct (todo : List Binding) (table : SupportTable) (old : DistinctSupports table) :
    DistinctSupports (todo.foldl supportStep table) := by
  induction todo generalizing table with
  | nil => exact old
  | cons d rest ih => exact ih _ (supportStep_distinct d old)

theorem compileSupports_distinct (defs : List Binding) : DistinctSupports (compileSupports defs) :=
  fold_distinct _ [] (by intro v; simp [supportAt])

theorem mem_forwardOrder (defs : List Binding) (d : Binding) : d ∈ forwardOrder defs ↔ d ∈ defs := by
  simp only [forwardOrder,List.mem_reverse,mem_reverseOrder]

theorem forwardOrder_sorted (defs : List Binding) : (forwardOrder defs).Pairwise fun a b => a.1 ≤ b.1 := by
  have sorted := List.pairwise_insertionSort (r := fun a b : Binding => b.1 ≤ a.1) defs
  exact sorted.reverse

def CorrectSupport (defs : List Binding) (v : Nat) (form : List Nat) : Prop :=
  (∀ a : Assignment, evalSupport form a = restoreAcyclic defs a v) ∧
    ∀ x ∈ form, lookup defs x = none

private theorem restoreAcyclic_binding {defs : List Binding} (ports : PortsEarlier defs)
    (keys : UniqueOutputs defs) (a : Assignment) (d : Binding) (used : d ∈ defs) :
    restoreAcyclic defs a d.1 = (restoreAcyclic defs a d.2.1 ^^ restoreAcyclic defs a d.2.2) :=
  (PolarityProjection.xorRows_exact ..).mp
    ((CNF.eval_flatMap_eq_true_iff ..).mp (restoreAcyclic_header ports keys a) d used)

private theorem fold_support_correct (defs todo : List Binding) (ports : PortsEarlier defs)
    (keys : UniqueOutputs defs) (within : todo ⊆ defs) (sorted : todo.Pairwise fun a b => a.1 ≤ b.1)
    (table : SupportTable) (distinct : DistinctSupports table)
    (good : ∀ v, v ∉ todo.map Prod.fst → CorrectSupport defs v (supportAt table v)) :
    ∀ v, CorrectSupport defs v (supportAt (todo.foldl supportStep table) v) := by
  induction todo generalizing table with
  | nil => exact fun v => good v (by simp)
  | cons d rest ih =>
    have order := List.pairwise_cons.mp sorted
    apply ih (fun e he => within (List.mem_cons_of_mem _ he)) order.2 _ (supportStep_distinct d distinct)
    intro v beyond
    by_cases same : v = d.1
    · subst v
      have used := within List.mem_cons_self
      have smaller (x : Nat) (lt : x < d.1) : x ∉ (d::rest).map Prod.fst := by
        intro seen
        obtain ⟨f,atKey,keyEq⟩ := List.mem_map.mp seen
        rcases List.mem_cons.mp atKey with rfl | later
        · omega
        · have after := order.1 f later
          omega
      have left := good d.2.1 (smaller _ (ports d used).1)
      have right := good d.2.2 (smaller _ (ports d used).2)
      rw [supportAt_step_same]
      refine ⟨fun a => ?_,fun x found => ?_⟩
      · rw [evalSupport_xor (distinct _) (distinct _),left.1,right.1,restoreAcyclic_binding ports keys a d used]
      · have both : supportXor (supportAt table d.2.1) (supportAt table d.2.2) ⊆
            supportAt table d.2.1 ++ supportAt table d.2.2 :=
          supportXor_subset (fun _ hit => List.mem_append_left _ hit)
            (fun _ hit => List.mem_append_right _ hit)
        exact (List.mem_append.mp (both found)).elim (left.2 x) (right.2 x)
    · rw [supportAt_step_other table d same]
      apply good
      simpa [same] using beyond

theorem compileSupports_correct (defs : List Binding) (ports : PortsEarlier defs) (keys : UniqueOutputs defs)
    (v : Nat) : CorrectSupport defs v (supportAt (compileSupports defs) v) := by
  unfold compileSupports
  apply fold_support_correct defs (forwardOrder defs) ports keys
    (fun d used => (mem_forwardOrder defs d).mp used) (forwardOrder_sorted defs)
    [] (by intro w; simp [supportAt]) _ v
  intro w unseen
  have free : lookup defs w = none := by
    apply List.find?_eq_none.mpr
    intro d used hit
    have name : d.1 = w := beq_iff_eq.mp hit
    exact unseen (List.mem_map.mpr ⟨d,(mem_forwardOrder defs d).mpr used,name⟩)
  refine ⟨fun a => ?_,?_⟩
  · simp [evalSupport,supportAt,restoreAcyclic_free a free]
  · intro x member
    have same : x = w := List.mem_singleton.mp member
    simpa [same] using free

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.evalSupport_xor
#print axioms CanonicalResidual.ParityElimination.compileSupports_correct
