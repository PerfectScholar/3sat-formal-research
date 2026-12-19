import ResidualGuardedParityDelayedSyndromeCNFFreePairGrid
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorAntichain

/-! On the crossed grid order, clause flags still force exponential retained tables. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

open Cofactor (Assignment)
open Cslib.Logic.PL NAEProjection Turing.MultiTapeTM

abbrev Tag := Fin 3 × Bool × Bool
abbrev Key (n : Nat) := Fin n × Tag

def pinNames (n : Nat) : List Nat := (List.finRange n).map fun i => name i.val pin
def pinCut (n : Nat) : Finset Nat := finish ∅ (pinNames n)
def remaining (n : Nat) : List Nat := (List.range (9*n)).filter fun x => x % 9 != 0

def gridProblem (n : Nat) : PlanProblem (Fin 0) (Key n) where
  indices := []
  allPairs := by intro i; exact Fin.elim0 i
  names := pinNames n ++ remaining n
  net := Fin.elim0
  pairNames := by intro i; exact Fin.elim0 i
  rows := fun key => namedRow key.1.val (baseRow key.2.1 key.2.2.1 key.2.2.2)
  clauses := (List.finRange n).flatMap fun i => lines.map (i,·)
  allClauses := by
    rintro ⟨i,l,v,b⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨(l,v,b),?_,rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨l,List.mem_finRange l,by cases v <;> cases b <;> simp⟩

theorem gridProblem_rows (n : Nat) :
    (gridProblem n).clauses.map (gridProblem n).rows = gridCNF n := by
  have order : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  simp only [gridProblem,gridCNF,List.map_flatMap,List.map_map,Function.comp_def]
  rw [← order,List.flatMap_map]
  rfl

def gridPrefix (n : Nat) : List (CutPlan (Fin 0) (Key n)) :=
  (gridProblem n).plans ∅ (pinNames n)

private theorem pinCut_iff {n : Nat} (i : Fin n) (p : Cell) :
    name i.val p ∈ pinCut n ↔ p = pin := by
  simp only [pinCut,mem_finish,Finset.notMem_empty,false_or,pinNames,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,same⟩
    exact (name_injective same.symm).2
  · rintro rfl
    exact ⟨i,rfl⟩

private theorem pinNames_nodup (n : Nat) : (pinNames n).Nodup :=
  (List.nodup_finRange n).map (fun _ _ same => Fin.ext ((name_injective same).1))

private theorem pin_mod (i : Nat) : (name i pin) % 9 = 0 := by
  simp [name,pin]

theorem grid_order_nodup (n : Nat) : (gridProblem n).names.Nodup := by
  change (pinNames n ++ remaining n).Nodup
  refine List.nodup_append.mpr ⟨pinNames_nodup n,List.nodup_range.filter _,?_⟩
  intro v hv w hw eq
  subst w
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  simp [remaining,pin_mod] at hw

private theorem gridPrefix_exact (n : Nat) :
    ReachableTable (gridProblem n).machine (pinCut n) (runPlans (gridPrefix n) (gridProblem n).seed) := by
  let p := gridProblem n
  have distinct := pinNames_nodup n
  have fresh : ∀ v ∈ pinNames n, v ∉ (∅ : Finset Nat) := by simp
  rw [gridPrefix,p.runPlans_eq p.seed_exact distinct fresh]
  exact runTable_exact p.machine_correct p.seed_exact distinct fresh

private theorem rowCells (i : Nat) (l : Fin 3) (v b : Bool) :
    namedRow i (baseRow l v b) = (List.finRange 3).map
      (fun k => (name i (if v then (k,l) else (l,k)),b)) := by
  simp [namedRow,baseRow,List.map_map,Function.comp_def]

private theorem name_in_schedule {n : Nat} (i : Fin n) (p : Cell) :
    name i.val p ∈ (gridProblem n).names := by
  change name i.val p ∈ pinNames n ++ remaining n
  by_cases cell : p = pin
  · subst p
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  · have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    have h₃ := i.isLt
    have range : name i.val p < 9*n := by unfold name; omega
    have nonzero : name i.val p % 9 ≠ 0 := by
      intro zero
      unfold name at zero
      apply cell
      exact Prod.ext (Fin.ext (by change p.1.val = 0; omega)) (Fin.ext (by change p.2.val = 0; omega))
    exact List.mem_append.mpr (Or.inr (by simp [remaining,range,nonzero]))

theorem grid_order_covers (n : Nat) : CoversClauseNames (gridProblem n).names (gridProblem n).rows := by
  intro key l used
  change l ∈ namedRow key.1.val (baseRow key.2.1 key.2.2.1 key.2.2.2) at used
  rw [rowCells] at used
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
  exact name_in_schedule key.1 _

private theorem all_rows_open (n : Nat) (key : Key n) :
    clauseDone (pinCut n) ((gridProblem n).rows key) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro closed
  let cell : Cell := if key.2.2.1 then (1,key.2.1) else (key.2.1,1)
  have used : (name key.1.val cell,key.2.2.2) ∈ (gridProblem n).rows key := by
    change (name key.1.val cell,key.2.2.2) ∈ namedRow key.1.val (baseRow key.2.1 key.2.2.1 key.2.2.2)
    rw [rowCells]
    exact List.mem_map.mpr ⟨(1 : Fin 3),List.mem_finRange _,rfl⟩
  have eq := (pinCut_iff key.1 cell).mp (clauseDone_iff.mp closed _ used)
  have zero : (1 : Fin 3) = 0 := by
    cases h : key.2.2.1
    · exact congrArg Prod.snd (show (key.2.1,1) = pin from by simpa [cell,h] using eq)
    · exact congrArg Prod.fst (show (1,key.2.1) = pin from by simpa [cell,h] using eq)
  exact (by decide : (1 : Fin 3) ≠ 0) zero

private def testKey {n : Nat} (i : Fin n) (b : Bool) : Key n := (i,0,false,b)

private theorem read_testFlag (n : Nat) (i : Fin n) (a : Assignment) (b : Bool) :
    readRecord (testKey i b) false ((gridProblem n).machine.state (pinCut n) a).2 =
      (a (name i.val pin) == b) := by
  let p := gridProblem n
  let row : Clause Nat := p.rows (testKey i b)
  have form : row = (List.finRange 3).map (fun k => (name i.val (0,k),b)) :=
    rowCells i.val 0 false b
  have first : (name i.val pin,b) ∈ row := by
    rw [form]
    exact List.mem_map.mpr ⟨(0 : Fin 3),List.mem_finRange _,rfl⟩
  have active : testKey i b ∈ clauseActive (pinCut n) p.rows := by
    apply mem_clauseActive.mpr
    exact ⟨List.any_eq_true.mpr ⟨_,first,decide_eq_true ((pinCut_iff i pin).mpr rfl)⟩,all_rows_open n _⟩
  have flag : clauseSeen (pinCut n) row a = (a (name i.val pin) == b) := by
    apply Bool.eq_iff_iff.mpr
    rw [clauseSeen_iff]
    constructor
    · rintro ⟨l,used,seen,ok⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp (form ▸ used)
      have eq := (pinCut_iff i (0,k)).mp seen
      change a (name i.val (0,k)) = b at ok
      rw [eq] at ok
      exact beq_iff_eq.mpr ok
    · intro good
      exact ⟨_,first,(pinCut_iff i pin).mpr rfl,beq_iff_eq.mp good⟩
  change readRecord (testKey i b) false (writeActive (clauseActive (pinCut n) p.rows)
      (clausesState (pinCut n) p.rows a) p.clauses) = _
  exact (read_writeActive _ _ _ ⟨_,active⟩ (p.allClauses _)).trans flag

private theorem prefix_good (n : Nat) (a : Assignment) :
    (gridProblem n).machine.good (pinCut n) a := by
  change HistoryOK (pinCut n) (gridProblem n).net a ∧ ClausesOK (pinCut n) (gridProblem n).rows a
  exact ⟨fun i => Fin.elim0 i,fun key h => by rw [all_rows_open n key] at h; contradiction⟩

theorem grid_pruned_table_lower (n : Nat) :
    2^n ≤ (runPrunedPlans (gridPrefix n) (gridProblem n).seed).length := by
  classical
  let p := gridProblem n
  let pruned := runPrunedPlans (gridPrefix n) p.seed
  let fullState (a : Assignment) := p.machine.state (pinCut n) a
  have preserves (bits : Fin n → Bool) :
      ∃ record ∈ pruned, ∀ i : Fin n, readRecord (testKey i true) false record.2 = bits i := by
    let a := stitched bits bits
    have value (i : Fin n) : a (name i.val pin) = bits i := by simp [a,stitched,i.isLt,localJoin]
    have cover := runPrunedPlans_cover (gridPrefix n) p.seed
    have full := (gridPrefix_exact n (fullState a)).mpr ⟨a,prefix_good n a,rfl⟩
    obtain ⟨record,kept,dom⟩ := cover.covers _ full
    obtain ⟨other,_,eq⟩ := (gridPrefix_exact n record).mp (cover.subset kept)
    rw [← eq] at dom
    refine ⟨record,kept,fun i => ?_⟩
    have flag := dom.2.2 (testKey i (bits i))
    change readRecord (testKey i (bits i)) false
      ((gridProblem n).machine.state (pinCut n) a).2 = true →
      readRecord (testKey i (bits i)) false
        ((gridProblem n).machine.state (pinCut n) other).2 = true at flag
    rw [read_testFlag,read_testFlag,value] at flag
    have same : other (name i.val pin) = bits i := beq_iff_eq.mp (flag (by simp))
    rw [← eq]
    exact (read_testFlag n i other true).trans (by simp [same])
  choose pick kept read using preserves
  let inject (bits : Fin n → Bool) : ↥pruned.toFinset := ⟨pick bits,List.mem_toFinset.mpr (kept bits)⟩
  have inj : Function.Injective inject := by
    intro a b eq
    funext i
    have same := congrArg (fun r : MixedRecord (Fin 0) (Key n) => readRecord (testKey i true) false r.2)
      (congrArg Subtype.val eq)
    exact (read a i).symm.trans (same.trans (read b i))
  have lower := (Nat.card_le_card_of_injective inject inj).trans
    (show Nat.card ↥pruned.toFinset ≤ pruned.length by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact List.toFinset_card_le pruned)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pruned] using lower

theorem grid_capped_unknown {n cap : Nat} (encI : Fin 0 ↪ List Bool) (encJ : Key n ↪ List Bool)
    (small : cap < 2^n) :
    decidePrunedListedCapped encI encJ (cap,(gridProblem n).listed) = none := by
  let p := gridProblem n
  have split : p.plans ∅ p.names = gridPrefix n ++ p.plans (pinCut n) (remaining n) :=
    p.plans_append ∅ (pinNames n) (remaining n)
  unfold decidePrunedListedCapped
  rw [listedPlans_eq,listedSeed_eq]
  cases result : runCappedPruned encI encJ (cap,p.plans ∅ p.names,p.seed) with
  | none => rfl
  | some table =>
    have reaches := (runCappedPruned_some_iff encI encJ cap (p.plans ∅ p.names) p.seed table).mp result
    have bound := reaches.2 (gridPrefix n) (p.plans (pinCut n) (remaining n)) split
    have size := SizedListEncoding.length_le (encA := encMixedRecord encI encJ)
      (encL := encRecordTable encI encJ) (runPrunedPlans (gridPrefix n) p.seed)
    exact (Nat.not_le_of_gt small ((grid_pruned_table_lower n).trans (size.trans bound))).elim

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_pruned_table_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_capped_unknown
