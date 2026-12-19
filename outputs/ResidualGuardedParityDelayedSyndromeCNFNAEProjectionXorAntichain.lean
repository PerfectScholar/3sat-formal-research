import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominanceExample
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominanceCapped

/-! Opposite binary clauses force complementary recorded flags and disjoint suffixes. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL
open Turing.MultiTapeTM

abbrev XorIndex (n : Nat) := Fin n × Bool

def disjointXorProblem (n : Nat) : PlanProblem (Fin 0) (XorIndex n) where
  indices := []
  allPairs := by intro i; exact Fin.elim0 i
  names := List.range n ++ (List.range n).map (n+·)
  net := Fin.elim0
  pairNames := by intro i; exact Fin.elim0 i
  rows := fun key => [(key.1.val,key.2),(n+key.1.val,key.2)]
  clauses := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  allClauses := by
    rintro ⟨i,b⟩
    apply List.mem_flatMap.mpr
    exact ⟨i,by simp,by cases b <;> simp⟩

def disjointXorPrefix (n : Nat) : List (CutPlan (Fin 0) (XorIndex n)) :=
  (disjointXorProblem n).plans ∅ (List.range n)

theorem disjointXor_prefix_of_schedule (n : Nat) :
    ∃ rest, (disjointXorProblem n).plans ∅ (disjointXorProblem n).names = disjointXorPrefix n ++ rest := by
  let p := disjointXorProblem n
  exact ⟨p.plans (disjointDone n) ((List.range n).map (n+·)),
    p.plans_append ∅ (List.range n) ((List.range n).map (n+·))⟩

private theorem xor_active {n : Nat} (key : XorIndex n) :
    key ∈ clauseActive (disjointDone n) (disjointXorProblem n).rows := by
  apply mem_clauseActive.mpr
  constructor
  · apply List.any_eq_true.mpr
    exact ⟨(key.1.val,key.2),by simp [disjointXorProblem],decide_eq_true (mem_disjointDone.mpr key.1.isLt)⟩
  · apply Bool.eq_false_of_not_eq_true
    intro closed
    have hit := clauseDone_iff.mp closed (n+key.1.val,key.2) (by simp [disjointXorProblem])
    have impossible := mem_disjointDone.mp hit
    omega

private theorem xor_history_good (n : Nat) (a : Assignment) :
    (disjointXorProblem n).machine.good (disjointDone n) a := by
  change HistoryOK (disjointDone n) (disjointXorProblem n).net a ∧
    ClausesOK (disjointDone n) (disjointXorProblem n).rows a
  constructor
  · intro i
    exact Fin.elim0 i
  · intro key closed
    have pending := (mem_clauseActive.mp (xor_active key)).2
    rw [closed] at pending
    cases pending

private theorem xor_flag {n : Nat} (a : Assignment) (key : XorIndex n) :
    clauseSeen (disjointDone n) ((disjointXorProblem n).rows key) a = (a key.1.val == key.2) := by
  have late : ¬ n+key.1.val < n := by omega
  simp [clauseSeen,disjointXorProblem,mem_disjointDone,key.1.isLt,late,Literal.eval]

theorem xor_readFlag {n : Nat} (a : Assignment) (key : XorIndex n) :
    readRecord key false ((disjointXorProblem n).machine.state (disjointDone n) a).2 =
      (a key.1.val == key.2) := by
  let p := disjointXorProblem n
  change readRecord key false (writeActive (clauseActive (disjointDone n) p.rows)
      (clausesState (disjointDone n) p.rows a) p.clauses) = (a key.1.val == key.2)
  exact (read_writeActive _ _ _ ⟨key,xor_active key⟩ (p.allClauses key)).trans (xor_flag a key)

private theorem xor_prefix_exact (n : Nat) :
    ReachableTable (disjointXorProblem n).machine (disjointDone n)
      (runPlans (disjointXorPrefix n) (disjointXorProblem n).seed) := by
  let p := disjointXorProblem n
  have fresh : ∀ v ∈ List.range n, v ∉ (∅ : Finset Nat) := by simp
  rw [disjointXorPrefix,p.runPlans_eq p.seed_exact List.nodup_range fresh]
  exact runTable_exact p.machine_correct p.seed_exact List.nodup_range fresh

private theorem no_xor_pair_information {n : Nat} (done : Finset Nat) (a b : Assignment) :
    cutState done (disjointXorProblem n).net a = cutState done (disjointXorProblem n).net b := by
  apply Prod.ext
  · funext v
    obtain ⟨_,i,_,_,_⟩ := mem_liveNames.mp v.property
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i.val

theorem xor_dominates_only_equal {n : Nat} (a b : Assignment)
    (dom : RecordDominates ((disjointXorProblem n).machine.state (disjointDone n) a)
      ((disjointXorProblem n).machine.state (disjointDone n) b)) :
    (disjointXorProblem n).machine.state (disjointDone n) a =
      (disjointXorProblem n).machine.state (disjointDone n) b := by
  let p := disjointXorProblem n
  have same (i : Fin n) : a i.val = b i.val := by
    have test := dom.2.2 (i,b i.val)
    rw [xor_readFlag,xor_readFlag] at test
    exact beq_iff_eq.mp (test (by simp))
  have clauses : clausesState (disjointDone n) p.rows a = clausesState (disjointDone n) p.rows b := by
    funext key
    change clauseSeen (disjointDone n) (p.rows key.val) a = clauseSeen (disjointDone n) (p.rows key.val) b
    rw [xor_flag, xor_flag, same key.val.1]
  exact congrArg (p.codec.encode (disjointDone n))
    (Prod.ext (no_xor_pair_information (n := n) _ a b) clauses)

theorem xor_pruned_mem_full (n : Nat) (s : MixedRecord (Fin 0) (XorIndex n)) :
    s ∈ runPrunedPlans (disjointXorPrefix n) (disjointXorProblem n).seed ↔
      s ∈ runPlans (disjointXorPrefix n) (disjointXorProblem n).seed := by
  let p := disjointXorProblem n
  have cover := runPrunedPlans_cover (disjointXorPrefix n) p.seed
  refine ⟨fun kept => cover.subset kept,?_⟩
  intro full
  obtain ⟨better,kept,dom⟩ := cover.covers s full
  obtain ⟨a,_,eqA⟩ := (xor_prefix_exact n better).mp (cover.subset kept)
  obtain ⟨b,_,eqB⟩ := (xor_prefix_exact n s).mp full
  have eq := xor_dominates_only_equal a b (eqA.symm ▸ eqB.symm ▸ dom)
  rwa [← eqA,eq,eqB] at kept

theorem xor_pruned_table_lower (n : Nat) :
    2^n ≤ (runPrunedPlans (disjointXorPrefix n) (disjointXorProblem n).seed).length := by
  classical
  let p := disjointXorProblem n
  let table := runPrunedPlans (disjointXorPrefix n) p.seed
  let pack (bits : Fin n → Bool) := p.machine.state (disjointDone n) (disjointAssignment bits)
  have present (bits : Fin n → Bool) : pack bits ∈ table :=
    (xor_pruned_mem_full n _).mpr ((xor_prefix_exact n _).mpr ⟨_,xor_history_good ..,rfl⟩)
  let inject (bits : Fin n → Bool) : ↥table.toFinset := ⟨pack bits,List.mem_toFinset.mpr (present bits)⟩
  have read (bits : Fin n → Bool) (i : Fin n) : readRecord (i,true) false (pack bits).2 = bits i := by
    change readRecord (i,true) false (p.machine.state (disjointDone n) (disjointAssignment bits)).2 = bits i
    simp [p,xor_readFlag,disjointAssignment,i.isLt]
  have different : Function.Injective inject := by
    intro a b same
    funext i
    have eq : pack a = pack b := congrArg Subtype.val same
    exact (read a i).symm.trans
      ((congrArg (fun r : MixedRecord (Fin 0) (XorIndex n) => readRecord (i,true) false r.2) eq).trans (read b i))
  have count := (Nat.card_le_card_of_injective inject different).trans
    (show Nat.card ↥table.toFinset ≤ table.length by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact List.toFinset_card_le table)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,table] using count

theorem xor_capped_unknown {n cap : Nat} (encI : Fin 0 ↪ List Bool) (encJ : XorIndex n ↪ List Bool)
    (small : cap < 2^n) :
    decidePrunedListedCapped encI encJ (cap,(disjointXorProblem n).listed) = none := by
  let p := disjointXorProblem n
  obtain ⟨rest,split⟩ := disjointXor_prefix_of_schedule n
  unfold decidePrunedListedCapped
  rw [listedPlans_eq,listedSeed_eq]
  cases result : runCappedPruned encI encJ (cap,p.plans ∅ p.names,p.seed) with
  | none => rfl
  | some table =>
    have reaches := (runCappedPruned_some_iff encI encJ cap (p.plans ∅ p.names) p.seed table).mp result
    have bound := reaches.2 (disjointXorPrefix n) rest split
    have size := SizedListEncoding.length_le (encA := encMixedRecord encI encJ)
      (encL := encRecordTable encI encJ) (runPrunedPlans (disjointXorPrefix n) p.seed)
    exact (Nat.not_le_of_gt small ((xor_pruned_table_lower n).trans (size.trans bound))).elim

theorem disjointXor_suffix_exact (n : Nat) (a z : Assignment) :
    (∀ k, ((disjointXorProblem n).rows k).eval (stitch (disjointDone n) a z) = true) ↔
      ∀ i : Fin n, z (n+i.val) = !(a i.val) := by
  have left (i : Fin n) : i.val ∈ disjointDone n := mem_disjointDone.mpr i.isLt
  have right (i : Fin n) : n+i.val ∉ disjointDone n := by
    intro seen
    have impossible := mem_disjointDone.mp seen
    omega
  have row (i : Fin n) (b : Bool) :
      ((disjointXorProblem n).rows (i,b)).eval (stitch (disjointDone n) a z) =
        ((a i.val == b) || (z (n+i.val) == b)) := by
    simp [disjointXorProblem,Clause.eval,Literal.eval,stitch,left i,right i]
  constructor
  · intro all i
    have low := all (i,false)
    have high := all (i,true)
    rw [row] at low high
    cases h₁ : a i.val <;> cases h₂ : z (n+i.val) <;> simp_all
  · rintro complement ⟨i,b⟩
    rw [row,complement i]
    cases a i.val <;> cases b <;> decide

theorem disjointXor_suffix_disjoint {n : Nat} {a b : Assignment} (different : ∃ i : Fin n, a i.val ≠ b i.val) :
    ¬ ∃ z, (∀ k, ((disjointXorProblem n).rows k).eval (stitch (disjointDone n) a z) = true) ∧
      (∀ k, ((disjointXorProblem n).rows k).eval (stitch (disjointDone n) b z) = true) := by
  rintro ⟨z,left,right⟩
  obtain ⟨i,apart⟩ := different
  have negs := ((disjointXor_suffix_exact n a z).mp left i).symm.trans
    ((disjointXor_suffix_exact n b z).mp right i)
  exact apart (Bool.not_inj negs)

theorem xor_suffix_cover_lower (n : Nat) (histories : List Assignment)
    (covers : ∀ a z : Assignment,
      (∀ k, ((disjointXorProblem n).rows k).eval (stitch (disjointDone n) a z) = true) →
      ∃ b ∈ histories, ∀ k, ((disjointXorProblem n).rows k).eval (stitch (disjointDone n) b z) = true) :
    2^n ≤ histories.length := by
  classical
  let pickSuffix (a : Assignment) : Assignment := fun v => !(a (v-n))
  have original (bits : Fin n → Bool) :
      ∀ k, ((disjointXorProblem n).rows k).eval
        (stitch (disjointDone n) (disjointAssignment bits) (pickSuffix (disjointAssignment bits))) = true := by
    apply (disjointXor_suffix_exact n _ _).mpr
    intro i
    change (!(disjointAssignment bits (n+i.val-n))) = (!(disjointAssignment bits i.val))
    rw [show n+i.val-n = i.val by omega]
  have saved (bits : Fin n → Bool) : ∃ b ∈ histories,
      ∀ k, ((disjointXorProblem n).rows k).eval
        (stitch (disjointDone n) b (pickSuffix (disjointAssignment bits))) = true :=
    covers _ _ (original bits)
  choose retained used accepts using saved
  have bitwise (bits : Fin n → Bool) (i : Fin n) : retained bits i.val = bits i := by
    have before := (disjointXor_suffix_exact n _ _).mp (original bits) i
    have after := (disjointXor_suffix_exact n _ _).mp (accepts bits) i
    have same := Bool.not_inj (after.symm.trans before)
    simpa [disjointAssignment,i.isLt] using same
  let pack (bits : Fin n → Bool) : ↥histories.toFinset :=
    ⟨retained bits,List.mem_toFinset.mpr (used bits)⟩
  have inj : Function.Injective pack := by
    intro a b same
    funext i
    exact (bitwise a i).symm.trans
      ((congrFun (congrArg Subtype.val same) i.val).trans (bitwise b i))
  have count := (Nat.card_le_card_of_injective pack inj).trans
    (show Nat.card ↥histories.toFinset ≤ histories.length by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact List.toFinset_card_le histories)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using count

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xor_pruned_table_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xor_capped_unknown
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.disjointXor_suffix_disjoint
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xor_suffix_cover_lower
