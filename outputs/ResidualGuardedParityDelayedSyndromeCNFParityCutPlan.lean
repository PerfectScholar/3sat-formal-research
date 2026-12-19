import ResidualGuardedParityDelayedSyndromeCNFParityCut
import ResidualGuardedParityDelayedSyndromeCNFPrunedSuffixCover
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominanceExample
import Mathlib.Data.Nat.Pairing

/-! Transfer the cut lower bound to numerical names and the actual pruned clause machine. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL
open Cofactor (Assignment)
open NAEProjection Turing.MultiTapeTM

def wireName {m : Nat} : Wire m → Nat :=
  Sum.elim Fin.val (fun e => m + Nat.pair e.val.1.val e.val.2.val)

theorem wireName_injective (m : Nat) : Function.Injective (@wireName m) := by
  rintro (u | e) (v | f) same
  · exact congrArg Sum.inl (Fin.ext same)
  · have bound := u.isLt
    change u.val = m + Nat.pair f.val.1.val f.val.2.val at same
    omega
  · have bound := v.isLt
    change m + Nat.pair e.val.1.val e.val.2.val = v.val at same
    omega
  · apply congrArg Sum.inr
    apply Subtype.ext
    change m + Nat.pair e.val.1.val e.val.2.val = m + Nat.pair f.val.1.val f.val.2.val at same
    obtain ⟨left,right⟩ := Nat.pair_eq_pair.mp (Nat.add_left_cancel same)
    exact Prod.ext (Fin.ext left) (Fin.ext right)

theorem wireName_lt {m : Nat} (w : Wire m) : wireName w < m + m^2 := by
  cases w with
  | inl i =>
    exact i.isLt.trans_le (Nat.le_add_right ..)
  | inr e =>
    have cap : max e.val.1.val e.val.2.val + 1 ≤ m := by
      have a := e.val.1.isLt
      have b := e.val.2.isLt
      omega
    have lt := (Nat.pair_lt_max_add_one_sq e.val.1.val e.val.2.val).trans_le
      (Nat.pow_le_pow_left cap 2)
    exact Nat.add_lt_add_left lt m

def encodeClause {m : Nat} (row : Clause (Wire m)) : Clause Nat :=
  row.map fun l => (wireName l.1,l.2)

def numericFormula (m : Nat) : CNF Nat := (formula m).map encodeClause

def pull {m : Nat} (a : Assignment) (w : Wire m) : Bool := a (wireName w)

theorem numeric_eval (m : Nat) (a : Assignment) : (numericFormula m).eval a = (formula m).eval (pull a) := by
  have row (r : Clause (Wire m)) : (encodeClause r).eval a = r.eval (pull a) := by
    simp only [encodeClause,Clause.eval,List.any_map,Function.comp_def]
    rfl
  simp only [numericFormula,CNF.eval,List.all_map,Function.comp_def,row]

theorem numeric_width (m : Nat) : ∀ r ∈ numericFormula m, r.length = 3 := by
  intro r used
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp used
  simpa only [encodeClause,List.length_map] using formula_ternary m row mem

theorem numeric_clause_bound (m : Nat) : (numericFormula m).length ≤ 4*m^2 := by
  simpa only [numericFormula,List.length_map] using formula_clause_bound m

theorem numeric_vars_bound {m v : Nat} (used : v ∈ (numericFormula m).vars) : v < m + m^2 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨r₀,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,_,eq⟩ := List.mem_map.mp lit
  have same : wireName l.1 = v := congrArg Prod.fst eq
  rw [← same]
  exact wireName_lt l.1

private noncomputable def lift {m : Nat} (a : Wire m → Bool) (v : Nat) : Bool := by
  classical
  exact if h : ∃ w, wireName w = v then a h.choose else false

private theorem pull_lift {m : Nat} (a : Wire m → Bool) : pull (lift a) = a := by
  classical
  funext w
  have existsName : ∃ w', wireName w' = wireName w := ⟨w,rfl⟩
  simp only [pull,lift,dite_eq_left existsName,wireName_injective m existsName.choose_spec]

abbrev ClauseIndex (m : Nat) := Fin (numericFormula m).length

def numericPlan (m : Nat) (order : List Nat) : PlanProblem (Fin 0) (ClauseIndex m) where
  indices := []
  allPairs := by intro i; exact Fin.elim0 i
  names := order
  net := Fin.elim0
  pairNames := by intro i; exact Fin.elim0 i
  rows := (numericFormula m).get
  clauses := List.finRange (numericFormula m).length
  allClauses := List.mem_finRange

theorem numericPlan_rows_eval (m : Nat) (order : List Nat) (a : Assignment) :
    (∀ k, ((numericPlan m order).rows k).eval a = true) ↔ (numericFormula m).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all row used
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem used
    exact all ⟨i,hi⟩
  · intro all k
    exact all _ (List.mem_of_getElem rfl)

theorem numericPlan_covers (m : Nat) {order : List Nat}
    (all : ∀ v ∈ (numericFormula m).vars, v ∈ order) :
    CoversClauseNames order (numericPlan m order).rows := by
  intro k l used
  exact all l.1 (CNF.mem_vars.mpr ⟨_,List.mem_of_getElem rfl,l.2,used⟩)

def cutWires (m : Nat) (done : Finset Nat) : Finset (Wire m) :=
  Finset.univ.filter fun w => wireName w ∈ done

@[simp] theorem mem_cutWires {m : Nat} {done : Finset Nat} {w : Wire m} :
    w ∈ cutWires m done ↔ wireName w ∈ done := by simp [cutWires]

theorem pull_stitch (m : Nat) (done : Finset Nat) (a b : Assignment) :
    pull (m := m) (NAEProjection.stitch done a b) = stitch (cutWires m done) (pull a) (pull b) := by
  funext w
  simp [pull,NAEProjection.stitch,stitch]

private theorem numeric_count_step (m : Nat) (v : Nat) (done : Finset Nat) :
    (pastTerminals (cutWires m (insert v done))).card ≤ (pastTerminals (cutWires m done)).card+1 := by
  by_cases terminal : v < m
  · let j : Fin m := ⟨v,terminal⟩
    have same : pastTerminals (cutWires m (insert v done)) = insert j (pastTerminals (cutWires m done)) := by
      ext i
      simp only [mem_pastTerminals,mem_cutWires,Finset.mem_insert,wireName,Sum.elim_inl]
      apply or_congr _ Iff.rfl
      change i.val = j.val ↔ i = j
      exact ⟨Fin.ext,congrArg Fin.val⟩
    rw [same]
    exact Finset.card_insert_le ..
  · have same : pastTerminals (cutWires m (insert v done)) = pastTerminals (cutWires m done) := by
      ext i
      have no : i.val ≠ v := fun eq => terminal (eq ▸ i.isLt)
      simp [wireName,no]
    rw [same]
    omega

private theorem numeric_balanced_prefix (n : Nat) (order : List Nat)
    (cover : ∀ v : Fin (2*n), v.val ∈ order) :
    ∃ first rest, order = first ++ rest ∧ (pastTerminals (cutWires (2*n) (finish ∅ first))).card = n := by
  let count := fun done => (pastTerminals (cutWires (2*n) done)).card
  have low : count ∅ ≤ n := by simp [count,cutWires,pastTerminals]
  have whole : pastTerminals (cutWires (2*n) ((∅ : Finset Nat) ∪ order.toFinset)) = Finset.univ := by
    ext i
    simp [wireName,cover i]
  have high : n ≤ count ((∅ : Finset Nat) ∪ order.toFinset) := by
    change n ≤ (pastTerminals (cutWires (2*n) ((∅ : Finset Nat) ∪ order.toFinset))).card
    rw [whole,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨first,rest,split,eq⟩ :=
    prefix_with_measure count (numeric_count_step (2*n)) order ∅ n low high
  refine ⟨first,rest,split,?_⟩
  have same : finish ∅ first = (∅ : Finset Nat) ∪ first.toFinset := by
    ext v
    simp [mem_finish]
  rwa [same]

theorem numeric_pruned_table_lower (n : Nat) (order : List Nat)
    (unique : order.Nodup) (cover : ∀ v : Fin (2*n), v.val ∈ order) :
    ∃ first rest, order = first ++ rest ∧
      let p := numericPlan (2*n) order
      2^n ≤ (runPrunedPlans (p.plans ∅ first) p.seed).length := by
  let p := numericPlan (2*n) order
  obtain ⟨first,rest,split,half⟩ := numeric_balanced_prefix n order cover
  have once : first.Nodup := List.Nodup.of_append_left (split ▸ unique)
  obtain ⟨histories,size,covers⟩ := p.pruned_clause_suffix_cover first once
  let done := finish ∅ first
  let typed := histories.map (pull (m := 2*n))
  have accepted : ∀ a b, (formula (2*n)).eval (stitch (cutWires (2*n) done) a b) = true →
      ∃ saved ∈ typed, (formula (2*n)).eval (stitch (cutWires (2*n) done) saved b) = true := by
    intro a b yes
    have yes' : (numericFormula (2*n)).eval (NAEProjection.stitch done (lift a) (lift b)) = true := by
      rwa [numeric_eval,pull_stitch,pull_lift,pull_lift]
    obtain ⟨saved,used,good⟩ := covers (lift a) (lift b) ((numericPlan_rows_eval ..).mpr yes')
    refine ⟨pull saved,List.mem_map.mpr ⟨saved,used,rfl⟩,?_⟩
    have actual := (numericPlan_rows_eval ..).mp good
    rw [numeric_eval,pull_stitch,pull_lift] at actual
    exact actual
  have large := balanced_cut_lower n half typed accepted
  exact ⟨first,rest,split,by simpa only [typed,List.length_map,size] using large⟩

theorem numeric_capped_unknown {n cap : Nat} {order : List Nat}
    (unique : order.Nodup) (cover : ∀ v : Fin (2*n), v.val ∈ order)
    (encI : Fin 0 ↪ List Bool) (encJ : ClauseIndex (2*n) ↪ List Bool) (small : cap < 2^n) :
    decidePrunedListedCapped encI encJ (cap,(numericPlan (2*n) order).listed) = none := by
  let p := numericPlan (2*n) order
  obtain ⟨first,rest,split,large⟩ := numeric_pruned_table_lower n order unique cover
  have cut : p.plans ∅ p.names = p.plans ∅ first ++ p.plans (finish ∅ first) rest := by
    change p.plans ∅ order = _
    rw [split,p.plans_append]
  unfold decidePrunedListedCapped
  rw [listedPlans_eq,listedSeed_eq]
  cases result : runCappedPruned encI encJ (cap,p.plans ∅ p.names,p.seed) with
  | none => rfl
  | some table =>
    have reaches := (runCappedPruned_some_iff encI encJ cap (p.plans ∅ p.names) p.seed table).mp result
    have bound := reaches.2 _ _ cut
    have size := SizedListEncoding.length_le (encA := encMixedRecord encI encJ)
      (encL := encRecordTable encI encJ) (runPrunedPlans (p.plans ∅ first) p.seed)
    exact (Nat.not_le_of_gt small (large.trans (size.trans bound))).elim

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_pruned_table_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_capped_unknown
