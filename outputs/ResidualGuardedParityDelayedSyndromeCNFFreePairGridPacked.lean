import ResidualGuardedParityDelayedSyndromeCNFFreePairGridBudget

/-! The same clauses under the consecutive-block order have uniformly small tables. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

open Cofactor (Assignment)
open Cslib.Logic.PL NAEProjection Turing.MultiTapeTM

def packedGrid (n : Nat) : PlanProblem (Fin 0) (Key n) :=
  {gridProblem n with
    names := List.range (9*n)
    pairNames := by intro i; exact Fin.elim0 i}

abbrev packedCut (t : Nat) : Finset Nat := finish ∅ (List.range t)

private theorem mem_packedCut {t v : Nat} : v ∈ packedCut t ↔ v < t := by simp [mem_finish]

private theorem belongs_to_block {n : Nat} (k : Key n) {l : Literal Nat}
    (used : l ∈ (packedGrid n).rows k) : 9*k.1.val ≤ l.1 ∧ l.1 < 9*k.1.val+9 := by
  change l ∈ namedRow k.1.val (baseRow k.2.1 k.2.2.1 k.2.2.2) at used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  have first := p.1.1.isLt
  have second := p.1.2.isLt
  change 9*k.1.val ≤ name k.1.val p.1 ∧ name k.1.val p.1 < 9*k.1.val+9
  unfold name
  omega

theorem packed_grid_covers (n : Nat) : CoversClauseNames (packedGrid n).names (packedGrid n).rows := by
  intro k l used
  have limits := belongs_to_block k used
  have block := k.1.isLt
  exact List.mem_range.mpr (by omega)

private theorem active_in_one_block {n t : Nat} (k : Key n)
    (active : k ∈ clauseActive (packedCut t) (packedGrid n).rows) : k.1.val = t/9 := by
  obtain ⟨started,openRow⟩ := mem_clauseActive.mp active
  obtain ⟨low,lowUsed,lowRead⟩ := List.any_eq_true.mp started
  have before : low.1 < t := mem_packedCut.mp (of_decide_eq_true lowRead)
  have left := (belongs_to_block k lowUsed).1
  have notPast : t < 9*k.1.val+9 := by
    by_contra! tooLate
    have closed := clauseDone_iff.mpr fun l used => mem_packedCut.mpr
      ((belongs_to_block k used).2.trans_le tooLate)
    rw [closed] at openRow
    contradiction
  omega

private def packedBits (t : Nat) (a : Assignment) (i : Fin 8) : Bool :=
  a (9*(t/9)+i.val)

private theorem read_of_packedBits {n t : Nat} {a b : Assignment} (equal : packedBits t a = packedBits t b)
    (k : ↥(clauseActive (packedCut t) (packedGrid n).rows))
    (l : Literal Nat) (used : l ∈ (packedGrid n).rows k.val) (seen : l.1 ∈ packedCut t) :
    a l.1 = b l.1 := by
  have block := active_in_one_block k.val k.property
  have first := (belongs_to_block k.val used).1
  have before := mem_packedCut.mp seen
  rw [block] at first
  let i : Fin 8 := ⟨l.1 - 9*(t/9),by omega⟩
  have atLit : 9*(t/9)+i.val = l.1 := by dsimp [i]; omega
  simpa only [packedBits,atLit] using congrFun equal i

private theorem packed_state_eq {n t : Nat} {a b : Assignment} (equal : packedBits t a = packedBits t b) :
    (packedGrid n).machine.state (packedCut t) a = (packedGrid n).machine.state (packedCut t) b := by
  let p := packedGrid n
  apply congrArg (p.codec.encode (packedCut t))
  apply Prod.ext
  · apply Prod.ext
    · funext v
      obtain ⟨_,i,_,_,_⟩ := mem_liveNames.mp v.property
      exact Fin.elim0 i
    · funext i
      exact Fin.elim0 i.val
  · funext k
    change clauseSeen (packedCut t) (p.rows k.val) a = clauseSeen (packedCut t) (p.rows k.val) b
    apply Bool.eq_iff_iff.mpr
    rw [clauseSeen_iff,clauseSeen_iff]
    constructor
    · rintro ⟨l,used,seen,bit⟩
      exact ⟨l,used,seen,(read_of_packedBits equal k l used seen).symm.trans bit⟩
    · rintro ⟨l,used,seen,bit⟩
      exact ⟨l,used,seen,(read_of_packedBits equal k l used seen).trans bit⟩

def packedTable (n t : Nat) : RecordTable (Fin 0) (Key n) :=
  let p := packedGrid n
  runPrunedPlans (p.plans ∅ (List.range t)) p.seed

private theorem packed_reached {n t : Nat} (r : MixedRecord (Fin 0) (Key n)) (used : r ∈ packedTable n t) :
    ∃ a : Assignment, (packedGrid n).machine.state (packedCut t) a = r := by
  let p := packedGrid n
  have fresh : ∀ x ∈ List.range t, x ∉ (∅ : Finset Nat) := by simp
  have full := (runPrunedPlans_cover (p.plans ∅ (List.range t)) p.seed).subset used
  rw [p.runPlans_eq p.seed_exact List.nodup_range fresh] at full
  obtain ⟨a,_,same⟩ := (runTable_exact p.machine_correct p.seed_exact List.nodup_range fresh r).mp full
  exact ⟨a,same⟩

theorem packed_grid_table_upper (n t : Nat) : (packedTable n t).length ≤ 256 := by
  classical
  let p := packedGrid n
  let table := packedTable n t
  have anti := runPrunedPlans_antichain (p.plans ∅ (List.range t)) p.seed
  have unique : table.Nodup := by
    apply List.Pairwise.imp (R := fun x y => ¬ RecordDominates x y ∧ ¬ RecordDominates y x) _ anti
    intro x y h equal
    subst y
    exact h.1 (RecordDominates.refl x)
  have realized (r : ↥table.toFinset) : ∃ a : Assignment, p.machine.state (packedCut t) a = r.val :=
    packed_reached r.val (List.mem_toFinset.mp r.property)
  choose a read using realized
  let encode (r : ↥table.toFinset) := packedBits t (a r)
  have distinct : Function.Injective encode := by
    intro x y same
    exact Subtype.ext ((read x).symm.trans ((packed_state_eq (n := n) same).trans (read y)))
  have count := Nat.card_le_card_of_injective encode distinct
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup unique,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,show 2^8 = 256 by decide,table] using count

private theorem packed_pair_empty (n t : Nat) (a : Assignment) :
    ((packedGrid n).machine.state (packedCut t) a).1 = ([],[]) := by
  let p := packedGrid n
  have empty : liveNames (packedCut t) p.net = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v live
    obtain ⟨_,i,_,_,_⟩ := mem_liveNames.mp live
    exact Fin.elim0 i
  change (writeActive (liveNames (packedCut t) p.net) (cutState (packedCut t) p.net a).1 p.names,
    writeActive (activeFactors (packedCut t) p.net) (cutState (packedCut t) p.net a).2 []) = _
  simp [empty,writeActive]

private theorem packed_record_bits {n t : Nat} (r : MixedRecord (Fin 0) (Key n)) (used : r ∈ packedTable n t) :
    (encMixedRecord (encXorFin 0) (encGridKey n) r).length ≤ 12*n*(8*n+85)+3 := by
  obtain ⟨a,rfl⟩ := packed_reached r used
  let p := packedGrid n
  let flags := writeActive (clauseActive (packedCut t) p.rows) (clausesState (packedCut t) p.rows a) p.clauses
  have shape : p.machine.state (packedCut t) a = (([],[]),flags) :=
    Prod.ext (packed_pair_empty n t a) rfl
  have count : flags.length ≤ 12*n := by
    simpa only [flags,writeActive,grid_clause_count,p,packedGrid] using
      List.length_filterMap_le _ p.clauses
  have each (q : Key n × Bool) (_ : q ∈ flags) :
      (encPair (encGridKey n) encBool q).length ≤ 4*n+42 := by
    have key := grid_key_bits q.1
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have bits := (length_encList_le (encPair (encGridKey n) encBool) flags each).trans
    (Nat.mul_le_mul_right _ count)
  rw [shape]
  simp only [encMixedRecord,encPairRecord,encAssociation,encEndpointRecord,length_encPair,
    encList_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
  rw [show 2*(4*n+42)+1 = 8*n+85 by omega] at bits
  omega

theorem packed_grid_table_bits (n t : Nat) :
    (encRecordTable (encXorFin 0) (encGridKey n) (packedTable n t)).length ≤ 600000*(n+1)^2 := by
  have bound := (length_encList_le (encMixedRecord (encXorFin 0) (encGridKey n)) (packedTable n t)
    (packed_record_bits (n := n) (t := t))).trans
    (Nat.mul_le_mul_right _ (packed_grid_table_upper n t))
  exact bound.trans (by nlinarith)

private theorem take_plans (n : Nat) (done : Finset Nat) (order : List Nat) (t : Nat) :
    ((packedGrid n).plans done order).take t = (packedGrid n).plans done (order.take t) := by
  induction order generalizing done t with
  | nil => simp [PlanProblem.plans]
  | cons x rest ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [PlanProblem.plans,List.take_succ_cons]
      rw [ih]

private theorem packed_input_lower (n : Nat) :
    n ≤ (encListedProblem (encXorFin 0) (encGridKey n) (packedGrid n).listed).length ∧
    1 ≤ (encListedProblem (encXorFin 0) (encGridKey n) (packedGrid n).listed).length := by
  let p := packedGrid n
  have clause_count : p.listed.2.2.length = 12*n := by
    simpa only [PlanProblem.listed,List.length_map,p,packedGrid] using grid_clause_count n
  have encoded := SizedListEncoding.length_le (encA := encClauseJob (encGridKey n))
    (encL := encList (encClauseJob (encGridKey n))) p.listed.2.2
  change p.listed.2.2.length ≤ (encList (encClauseJob (encGridKey n)) p.listed.2.2).length at encoded
  rw [clause_count] at encoded
  change n ≤ (encPair (encList encNat) (encPair (encList (encPairJob (encXorFin 0)))
      (encList (encClauseJob (encGridKey n)))) p.listed).length ∧
    1 ≤ (encPair (encList encNat) (encPair (encList (encPairJob (encXorFin 0)))
      (encList (encClauseJob (encGridKey n)))) p.listed).length
  simp only [length_encPair]
  omega

theorem packed_grid_fixed_cap (n : Nat) :
    decidePrunedListedPoly (encXorFin 0) (encGridKey n) 22 (packedGrid n).listed = some true := by
  let p := packedGrid n
  let cap := listedPolyBudget (encXorFin 0) (encGridKey n) 22 p.listed
  let table := runPrunedPlans (p.plans ∅ p.names) p.seed
  have fits : 600000*(n+1)^2 ≤ cap := by
    have bounds := packed_input_lower n
    let N := (encListedProblem (encXorFin 0) (encGridKey n) p.listed).length
    have low : n ≤ N := bounds.1
    have pos : 1 ≤ N := bounds.2
    change 600000*(n+1)^2 ≤ (N+1)^22
    rw [show 22 = 20+2 by decide,pow_add]
    apply Nat.mul_le_mul
    · exact (by decide : 600000 ≤ 2^20).trans (Nat.pow_le_pow_left (by omega) _)
    · exact Nat.pow_le_pow_left (by omega) _
  have run : runCappedPruned (encXorFin 0) (encGridKey n) (cap,p.plans ∅ p.names,p.seed) = some table := by
    apply (runCappedPruned_some_iff _ _ _ _ _ _).mpr
    refine ⟨rfl,fun first suffix split => ?_⟩
    have first_eq : first = p.plans ∅ (List.range (min first.length (9*n))) := by
      have same := congrArg (fun plans : List (CutPlan (Fin 0) (Key n)) => plans.take first.length) split
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length] at same
      change ((packedGrid n).plans ∅ (List.range (9*n))).take first.length = first at same
      rw [take_plans,List.take_range] at same
      exact same.symm
    rw [first_eq]
    exact (packed_grid_table_bits n _).trans fits
  have output : decidePrunedListedCapped (encXorFin 0) (encGridKey n) (cap,p.listed) =
      some (!table.isEmpty) := by
    unfold decidePrunedListedCapped
    rw [listedPlans_eq,listedSeed_eq,run]
    rfl
  let a := assignBlocks (fun _ => pattern 0 0 false)
  have good : (gridCNF n).eval a = true := (grid_eval n a).mpr
    (fun _ _ => by simpa [a] using pattern_good 0 0 false)
  have allRows : ∀ k, (p.rows k).eval a = true := by
    intro k
    apply (CNF.eval_eq_true_iff ..).mp good
    rw [← gridProblem_rows n]
    exact List.mem_map.mpr ⟨k,p.allClauses k,rfl⟩
  have answer := (decidePrunedListedCapped_exact p (encXorFin 0) (encGridKey n)
    List.nodup_range (packed_grid_covers n) output).mpr ⟨a,fun i => Fin.elim0 i,allRows⟩
  change decidePrunedListedCapped (encXorFin 0) (encGridKey n) (cap,p.listed) = some true
  rw [output,answer]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.packed_grid_table_upper
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.packed_grid_table_bits
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.packed_grid_fixed_cap
