import AffineConditionalSyndromeRank

/-! Pack the source of the explicit-bank lower bound directly into independent option lists. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators

variable {J P : Type} [DecidableEq J] [DecidableEq P]

def oneHot (target : Bits) (column : J × P → Bits) (groups : List J) (positions : List P) : Blocks :=
  groups.map fun j => zeroWord target :: positions.map (fun p => column (j,p))

def Confined (groups : List J) (s : Finset (J × P)) : Prop := ∀ v ∈ s, v.1 ∈ groups

private theorem fresh_insert {s : Finset (J × P)} {j : J} {p : P}
    (old : AtMostOne s) (fresh : ∀ w, (j,w) ∉ s) : AtMostOne (insert (j,p) s) := by
  intro k a b ha hb
  rcases Finset.mem_insert.mp ha with first | first
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
    rcases Finset.mem_insert.mp hb with same | off
    · exact (Prod.mk.inj same).2.symm
    · exact (fresh b off).elim
  · rcases Finset.mem_insert.mp hb with second | second
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj second
      exact (fresh a first).elim
    · exact old k a b first second

theorem oneHot_exact (target : Bits) (column : J × P → Bits) (groups : List J) (positions : List P)
    (each : ∀ p, p ∈ positions) (unique : groups.Nodup) (z : Word target.length) :
    z ∈ choices target.length (oneHot target column groups positions) ↔
      ∃ s : Finset (J × P), AtMostOne s ∧ Confined groups s ∧
        (∑ v ∈ s, ofList target.length (column v)) = z := by
  classical
  induction groups generalizing z with
  | nil =>
    constructor
    · intro eq
      have zero : z = 0 := eq
      exact ⟨∅,by simp [AtMostOne],by simp [Confined],by simp [zero]⟩
    · rintro ⟨s,_,names,sum⟩
      have none : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv =>
        List.not_mem_nil (names v hv))
      simp [oneHot,choices,none] at sum ⊢
      exact sum.symm
  | cons j rest ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    constructor
    · rintro ⟨opt,listed,w,inside,rfl⟩
      obtain ⟨s,ok,scope,sum⟩ := (ih tailUnique w).mp inside
      have no : ∀ p, (j,p) ∉ s := fun p hp => fresh (scope _ hp)
      rcases List.mem_cons.mp listed with rfl | other
      · exact ⟨s,ok,fun v hv => List.mem_cons_of_mem _ (scope v hv),by rw [sum,read_zero,zero_add]⟩
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp other
        refine ⟨insert (j,p) s,fresh_insert ok no,fun v hv => ?_,by
          rw [Finset.sum_insert (no p),sum]⟩
        rcases Finset.mem_insert.mp hv with rfl | old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (scope v old)
    · rintro ⟨s,ok,scope,sum⟩
      let tail := s.filter fun v => v.1 ≠ j
      have child : AtMostOne tail := fun k a b ha hb =>
        ok k a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      have childNames : Confined rest tail := fun v hv =>
        (List.mem_cons.mp (scope v (Finset.mem_filter.mp hv).1)).resolve_left (Finset.mem_filter.mp hv).2
      let w := ∑ v ∈ tail, ofList target.length (column v)
      have tailChoice := (ih tailUnique w).mpr ⟨tail,child,childNames,rfl⟩
      by_cases used : ∃ p, (j,p) ∈ s
      · obtain ⟨p,hp⟩ := used
        have pieces : s = insert (j,p) tail := by
          ext v
          rcases v with ⟨k,q⟩
          constructor
          · intro seen
            by_cases same : k = j
            · subst k
              have eq := ok j q p seen hp
              exact Finset.mem_insert.mpr (.inl (by simp [eq]))
            · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨seen,same⟩))
          · intro seen
            rcases Finset.mem_insert.mp seen with same | later
            · exact same.symm ▸ hp
            · exact (Finset.mem_filter.mp later).1
        have absent : (j,p) ∉ tail := by simp [tail]
        have value : ofList target.length (column (j,p)) + w = z := by
          rw [pieces,Finset.sum_insert absent] at sum
          exact sum
        exact ⟨column (j,p),List.mem_cons_of_mem _ (List.mem_map_of_mem (each p)),w,tailChoice,value⟩
      · have all : tail = s := Finset.filter_eq_self.mpr (fun v hv same =>
          have pairEq : v = (j,v.2) := Prod.ext same rfl
          used ⟨v.2,pairEq ▸ hv⟩)
        exact ⟨zeroWord target,List.mem_cons_self,w,tailChoice,by rw [read_zero,zero_add]; simpa [w,all] using sum⟩

def coefficients (es : List (AffineEquation (J × P))) (v : J × P) : Bits :=
  es.map fun e => (e.vars.map (· == v)).sum

private theorem sum_reads (vs : List (J × P)) (s : Finset (J × P)) :
    (∑ v ∈ s, (vs.map (· == v)).sum) = (vs.map fun v => decide (v ∈ s)).sum := by
  classical
  induction vs with
  | nil => simp
  | cons u vs ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
    have bit : (∑ v ∈ s, (u == v)) = decide (u ∈ s) := by
      by_cases present : u ∈ s
      · rw [Finset.sum_eq_single_of_mem u present]
        · simp [present]
        · intro v hv ne
          simp [Ne.symm ne,Bool.zero_eq_false]
      · have all : (∑ v ∈ s, (u == v)) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have ne : u ≠ v := fun eq => present (eq.symm ▸ hv)
          simp [ne,Bool.zero_eq_false]
        simp [all,present,Bool.zero_eq_false]
    rw [bit]

private theorem read_map {A : Type} (f : A → Bool) (xs : List A) {m : Nat} (i : Fin m)
    (inside : i.val < xs.length) : ofList m (xs.map f) i = f (xs[i.val]) := by
  unfold ofList
  rw [List.getD_eq_getElem _ _ (by simpa using inside),List.getElem_map]

theorem packed_guard_exact (es : AffineSystem (J × P)) (s : Finset (J × P)) :
    (∑ v ∈ s, ofList (es.map AffineEquation.rhs).length (coefficients es v)) =
      ofList (es.map AffineEquation.rhs).length (es.map AffineEquation.rhs) ↔
        es.Holds (fun v => decide (v ∈ s)) := by
  have read (i : Fin (es.map AffineEquation.rhs).length) :
      ((∑ v ∈ s, ofList (es.map AffineEquation.rhs).length (coefficients es v)) i) =
        ((es[i.val]'(by simpa using i.isLt)).vars.map fun v => decide (v ∈ s)).sum := by
    rw [Finset.sum_apply]
    have inScope : i.val < es.length := by simpa using i.isLt
    simp only [coefficients,read_map _ _ i inScope]
    exact sum_reads _ _
  constructor
  · intro equal e seen
    obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp seen
    let j : Fin (es.map AffineEquation.rhs).length := ⟨i,by simpa using inside⟩
    have bit := congrFun equal j
    rw [read,read_map _ _ j inside] at bit
    simpa [AffineEquation.Holds,j,eq] using bit
  · intro law
    funext i
    rw [read,read_map _ _ i (by simpa using i.isLt)]
    exact law (es[i.val]'(by simpa using i.isLt)) (List.getElem_mem (by simpa using i.isLt))

def pack (r m : Nat) (guards : List (AffineEquation (Fin r × Fin m))) : Bits × Blocks :=
  let target := guards.map AffineEquation.rhs
  (target,oneHot target (coefficients guards) (List.finRange r) (List.finRange m))

theorem pack_exact (r m : Nat) (guards : AffineSystem (Fin r × Fin m)) :
    let q := pack r m guards
    ofList q.1.length q.1 ∈ choices q.1.length q.2 ↔
      ∃ s ∈ exclusionModels r m, guards.Holds (fun v => decide (v ∈ s)) := by
  dsimp [pack]
  rw [oneHot_exact _ _ _ _ (by simp) (List.nodup_finRange _)]
  simp [exclusionModels,exclusionRows_exact,Confined,packed_guard_exact]

theorem pack_size (r m : Nat) (guards : List (AffineEquation (Fin r × Fin m))) :
    let q := pack r m guards
    q.1.length = guards.length ∧ q.2.length = r ∧
      ∀ block ∈ q.2, block.length = m+1 ∧ ∀ v ∈ block, v.length = guards.length := by
  simp [pack,oneHot,zeroWord,coefficients]

theorem pack_log_family (t : Nat) (guards : AffineSystem (Fin (t+1) × Fin (2^t)))
    (bounded : guards.length ≤ t+1) :
    let q := pack (t+1) (2^t) guards
    ∃ b, run (2^(t+1)) q.1 q.2 = some b ∧
      (b = true ↔ ∃ s ∈ exclusionModels (t+1) (2^t), guards.Holds (fun v => decide (v ∈ s))) := by
  let q := pack (t+1) (2^t) guards
  have width : q.1.length ≤ t+1 := ((pack_size _ _ guards).1).trans_le bounded
  have cap : cutBudget q.1 [] q.2 (2^(t+1)) := by
    intro i _
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ((cutRank_le _ _).trans width)
  obtain ⟨b,ok⟩ := run_within_cutBudget cap
  exact ⟨b,ok,(run_exact ok).trans (pack_exact _ _ guards)⟩

def query (t : Nat) (guards : List (AffineEquation (Fin (t+1) × Fin (2^t))))
    (law : AffineEquation (Fin (t+1) × Fin (2^t))) : Option Bool :=
  let combined := pack (t+1) (2^t) (⟨law.vars,!law.rhs⟩ :: guards)
  (run (2^(t+1)) combined.1 combined.2).map Bool.not

theorem query_log_family (t : Nat) (guards : AffineSystem (Fin (t+1) × Fin (2^t)))
    (law : AffineEquation (Fin (t+1) × Fin (2^t))) (bounded : guards.length ≤ t) :
    ∃ b, query t guards law = some b ∧
      (b = true ↔ ∀ s ∈ exclusionModels (t+1) (2^t),
        guards.Holds (fun v => decide (v ∈ s)) → law.Holds (fun v => decide (v ∈ s))) := by
  let neg := (⟨law.vars,!law.rhs⟩ : AffineEquation (Fin (t+1) × Fin (2^t)))
  obtain ⟨b,done,explains⟩ := pack_log_family t (neg :: guards) (by simpa using bounded)
  have contrast (a : (Fin (t+1) × Fin (2^t)) → Bool) : neg.Holds a ↔ ¬law.Holds a := by
    change (law.vars.map a).sum = !law.rhs ↔ ¬ (law.vars.map a).sum = law.rhs
    generalize (law.vars.map a).sum = x
    generalize law.rhs = y
    cases x <;> cases y <;> decide
  refine ⟨!b,by simpa [query,neg] using congrArg (Option.map Bool.not) done,?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ (b = true)) ↔ _
  rw [explains]
  constructor
  · intro no s scope guard
    by_contra violates
    exact no ⟨s,scope,fun e used => (List.mem_cons.mp used).elim
      (fun same => same.symm ▸ (contrast _).mpr violates) (fun old => guard e old)⟩
  · rintro forces ⟨s,scope,model⟩
    exact (contrast _).mp (model neg List.mem_cons_self)
      (forces s scope (fun e used => model e (List.mem_cons_of_mem _ used)))

end BooleanWitnessAlgebra.Conditional.Syndrome
