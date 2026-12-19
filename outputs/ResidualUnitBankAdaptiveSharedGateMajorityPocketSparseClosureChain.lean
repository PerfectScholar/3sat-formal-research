import ResidualUnitBankAdaptiveSharedGateMajorityPocketSparseClosure

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure.Chain

open Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount)

set_option maxHeartbeats 1000000

def wire (k : Nat) : Nat := k+1
def front (k : Nat) : Clause Nat := [(wire k,true),(wire (k+1),true)]
def middle (k : Nat) : Clause Nat := [(wire k,false),(wire (k+1),true),(wire (k+2),true)]
def link (k : Nat) : Clause Nat := [(wire k,false),(wire (k+1),true)]
def exitRow (k : Nat) : Clause Nat := [(wire (k+1),false),(0,true)]
def trail (k m : Nat) : CNF Nat := (List.range' k m).map middle ++ [link (k+m),exitRow (k+m)]
def source (k m : Nat) : CNF Nat := trail k m ++ [front k]

private theorem trail_succ (k m : Nat) : trail k (m+1) = middle k :: trail (k+1) m := by
  simp [trail,List.range'_succ,Nat.add_left_comm,Nat.add_comm]

private theorem trail_before (k m i : Nat) (earlier : i < k) {r : Clause Nat} (used : r ∈ trail k m) :
    PairProjection.touches (wire i,wire i) r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨b,lit⟩ : ∃ b : Bool,(wire i,b) ∈ r := by
    rcases (SinglePairPivot.touches_iff ..).mp yes with a | b
    · exact ⟨false,a⟩
    · exact ⟨true,b⟩
  simp only [trail,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with along | rfl | rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp along
    have start := (List.mem_range'_1.mp hj).1
    simp only [middle,wire,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq | eq <;> omega
  · simp only [link,wire,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq <;> omega
  · simp only [exitRow,wire,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq <;> omega

private theorem local_count (f : CNF Nat) (v : Nat) (b : Bool) :
    rowCount f (v,b) = rowCount (BoundedPivot.localRows (f,v)) (v,b) := by
  simp only [rowCount,List.countP_eq_length_filter,BoundedPivot.localRows,BoundedPivot.endpoints,PairProjection.localRows,
    List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r _
  by_cases member : (v,b) ∈ r
  · have yes : PairProjection.touches (v,v) r = true := (SinglePairPivot.touches_iff ..).mpr (by cases b <;> simp_all)
    simp [yes]
  · simp [member]

private theorem local_zero (k : Nat) : BoundedPivot.localRows (source k 0,wire k) = [link k,front k] := by
  have ne : wire (k+1) ≠ wire k := by unfold wire; omega
  have not0 : wire k ≠ 0 := by unfold wire; omega
  simp [BoundedPivot.localRows,BoundedPivot.endpoints,PairProjection.localRows,PairProjection.touches,
    source,trail,link,exitRow,front,ne,Ne.symm not0]

private theorem local_succ (k m : Nat) : BoundedPivot.localRows (source k (m+1),wire k) = [middle k,front k] := by
  have drop : (trail (k+1) m).filter (PairProjection.touches (wire k,wire k)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by rw [trail_before _ _ _ (by omega) hr]; decide)
  change ((trail k (m+1) ++ [front k]).filter (PairProjection.touches (wire k,wire k))) = _
  rw [trail_succ,List.cons_append,List.filter_cons,List.filter_append,drop]
  simp [PairProjection.touches,middle,front]

private theorem first_sparse (k m : Nat) : PrivatePairBatch.Sparse (source k m) (wire k) := by
  intro b
  rw [local_count]
  have ne₁ : wire (k+1) ≠ wire k := by unfold wire; omega
  have ne₂ : wire (k+2) ≠ wire k := by unfold wire; omega
  cases m with
  | zero => rw [local_zero]; cases b <;> simp [rowCount,link,front,ne₁.symm]
  | succ m => rw [local_succ]; cases b <;> simp [rowCount,middle,front,ne₁.symm,ne₂.symm]

private theorem variable_range {v k m : Nat} (used : v ∈ (source k m).vars) :
    v = 0 ∨ ∃ i, k ≤ i ∧ i ≤ k+m+1 ∧ v = wire i := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  simp only [source,trail,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (along | rfl | rfl) | rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp along
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hj
    simp only [middle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq | eq
    · exact .inr ⟨j,by omega,by omega,eq.1⟩
    · exact .inr ⟨j+1,by omega,by omega,eq.1⟩
    · exact .inr ⟨j+2,by omega,by omega,eq.1⟩
  · simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq
    · exact .inr ⟨k+m,by omega,by omega,eq.1⟩
    · exact .inr ⟨k+m+1,by omega,by omega,eq.1⟩
  · simp only [exitRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq
    · exact .inr ⟨k+m+1,by omega,by omega,eq.1⟩
    · exact .inl eq.1
  · simp only [front,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with eq | eq
    · exact .inr ⟨k,by omega,by omega,eq.1⟩
    · exact .inr ⟨k+1,by omega,by omega,eq.1⟩

private theorem two_rows {f : CNF Nat} {l : Literal Nat} {r s : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (a : l ∈ r) (b : l ∈ s) (different : r ≠ s) : ¬ rowCount f l ≤ 1 := by
  intro cap
  let rows := f.filter (fun r => r.contains l)
  have rp : r ∈ rows := List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr a⟩
  have sp : s ∈ rows := List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr b⟩
  have tiny : rows.length ≤ 1 := by simpa [rows,rowCount,List.countP_eq_length_filter] using cap
  have nonempty := List.length_pos_of_mem rp
  have one : rows.length = 1 := by omega
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
  rw [hx] at rp sp
  exact different ((List.mem_singleton.mp rp).trans (List.mem_singleton.mp sp).symm)

private theorem middle_in {j k m : Nat} (lo : k ≤ j) (hi : j < k+m) : middle j ∈ source k m :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range'_1.mpr ⟨lo,hi⟩)))

private theorem link_in (k m : Nat) : link (k+m) ∈ source k m := by simp [source,trail]
private theorem front_in (k m : Nat) : front k ∈ source k m := by simp [source]

private theorem later_dense {i k m : Nat} (later : k < i) (last : i ≤ k+m+1) :
    ¬ PrivatePairBatch.Sparse (source k m) (wire i) := by
  intro sparse
  have limit := sparse true
  by_cases adjacent : i = k+1
  · subst i
    cases m with
    | zero =>
      apply two_rows (front_in k 0) (link_in k 0) ?_ ?_ ?_ limit
      · simp [front]
      · simp [link]
      · simp [front,link]
    | succ m =>
      apply two_rows (front_in k (m+1)) (middle_in (j := k) (by omega) (by omega)) ?_ ?_ ?_ limit
      · simp [front]
      · simp [middle]
      · intro same; have n := congrArg List.length same; simp [front,middle] at n
  · have k₂ : k ≤ i-2 := by omega
    have hi₂ : i-2 < k+m := by omega
    have plus₂ : i-2+2 = i := by omega
    have plus₁ : i-1+1 = i := by omega
    have inFirst : (wire i,true) ∈ middle (i-2) := by simp [middle,plus₂]
    by_cases endpoint : i = k+m+1
    · apply two_rows (middle_in k₂ hi₂) (link_in k m) inFirst ?_ ?_ limit
      · simp [link,endpoint]
      · intro same; have n := congrArg List.length same; simp [middle,link] at n
    · apply two_rows (middle_in k₂ hi₂) (middle_in (j := i-1) (by omega) (by omega)) inFirst ?_ ?_ limit
      · simp [middle,plus₁]
      · intro eq
        have names := congrArg (fun r : Clause Nat => (r.getD 0 (0,false)).1) eq
        change wire (i-2) = wire (i-1) at names
        unfold wire at names
        omega

theorem exact_schedule (k m : Nat) : scheduled [0] (source k m) = [wire k] := by
  have single (v : Nat) : v ∈ scheduled [0] (source k m) ↔ v = wire k := by
    constructor
    · intro member
      obtain ⟨⟨live,sparse⟩,off⟩ := (scheduled_exact ..).mp member
      rcases variable_range live with rfl | ⟨i,lo,hi,rfl⟩
      · exact (off (by simp)).elim
      · by_cases same : i = k
        · simp [same]
        · exact (later_dense (by omega) hi sparse).elim
    · rintro rfl
      have live : wire k ∈ (source k m).vars := CNF.mem_vars.mpr ⟨front k,front_in k m,true,by simp [front]⟩
      exact (scheduled_exact ..).mpr ⟨⟨live,first_sparse k m⟩,by simp [wire]⟩
  apply List.Perm.eq_singleton
  have nodup : (scheduled [0] (source k m)).Nodup := (PrivatePairBatch.schedule_nodup _).filter _
  apply (List.perm_ext_iff_of_nodup nodup (List.nodup_singleton _)).mpr
  intro v
  rw [List.mem_singleton]
  exact single v

private theorem outside_succ (k m : Nat) : BoundedPivot.outsideRows (source k (m+1),wire k) = trail (k+1) m := by
  have rest : (trail (k+1) m).filter (fun r => !PairProjection.touches (wire k,wire k) r) = trail (k+1) m :=
    List.filter_eq_self.mpr fun r hr => by simp [trail_before (k+1) m k (by omega) hr]
  change ((trail k (m+1) ++ [front k]).filter (fun r => !PairProjection.touches (wire k,wire k) r)) = _
  rw [trail_succ,List.cons_append,List.filter_cons,List.filter_append,rest]
  simp [PairProjection.touches,middle,front]

private theorem outside_zero (k : Nat) : BoundedPivot.outsideRows (source k 0,wire k) = [exitRow k] := by
  have ne : wire (k+1) ≠ wire k := by unfold wire; omega
  have not0 : wire k ≠ 0 := by unfold wire; omega
  simp [BoundedPivot.outsideRows,BoundedPivot.endpoints,PairProjection.outsideRows,PairProjection.touches,
    source,trail,link,exitRow,front,ne,Ne.symm not0]

private theorem phase_pair (p : BoundedPivot.Input) (a b : Clause Nat)
    (loc : BoundedPivot.localRows p = [(p.2,false)::b,(p.2,true)::a])
    (awayA : ∀ l ∈ a,l.1 ≠ p.2) (awayB : ∀ l ∈ b,l.1 ≠ p.2) :
    BoundedPivot.phase p false = [a] ∧ BoundedPivot.phase p true = [b] := by
  have noA (s : Bool) : (p.2,s) ∉ a := fun h => awayA _ h rfl
  have noB (s : Bool) : (p.2,s) ∉ b := fun h => awayB _ h rfl
  have filterA (s : Bool) : a.filter (fun l => !decide (l = (p.2,s))) = a :=
    List.filter_eq_self.mpr fun l hl => by
      have away : l ≠ (p.2,s) := fun h => awayA _ hl (congrArg Prod.fst h)
      simp [away]
  have filterB (s : Bool) : b.filter (fun l => !decide (l = (p.2,s))) = b :=
    List.filter_eq_self.mpr fun l hl => by
      have away : l ≠ (p.2,s) := fun h => awayB _ hl (congrArg Prod.fst h)
      simp [away]
  simp [BoundedPivot.phase,loc,CNF.restrict,noA,noB,filterA,filterB]

private theorem merged_step (f : CNF Nat) (v : Nat) (a b : Clause Nat)
    (p₀ : BoundedPivot.phase (f,v) false = [a]) (p₁ : BoundedPivot.phase (f,v) true = [b]) :
    PrivatePairBatch.step f v = BoundedPivot.outsideRows (f,v) ++ [(a++b).dedup] := by
  have ready : SinglePairPivot.eligible (f,v) = true := (SinglePairPivot.eligible_iff _).mpr (by
    intro bit; cases bit <;> simp [p₀,p₁])
  simp [PrivatePairBatch.step,ready,BoundedPivot.output,BoundedPivot.summary,p₀,p₁,PairProjection.disjoin,
    CrossingProjection.resolve]

theorem sweep_succ (k m : Nat) : sweep [0] (source k (m+1)) = source (k+1) m := by
  let tailA : Clause Nat := [(wire (k+1),true)]
  let tailB : Clause Nat := [(wire (k+1),true),(wire (k+2),true)]
  have phases := phase_pair (source k (m+1),wire k) tailA tailB (local_succ k m)
    (by simp [tailA,wire]) (by simp [tailB,wire])
  rw [sweep,exact_schedule]
  change PrivatePairBatch.step (source k (m+1)) (wire k) = _
  rw [merged_step _ _ _ _ phases.1 phases.2,outside_succ]
  have apart : wire (k+1) ≠ wire (k+2) := by unfold wire; omega
  simp [tailA,tailB,source,front,Nat.add_assoc,apart]

def finalPair (k : Nat) : CNF Nat := [exitRow k,[(wire (k+1),true)]]

theorem sweep_zero (k : Nat) : sweep [0] (source k 0) = finalPair k := by
  let tail : Clause Nat := [(wire (k+1),true)]
  have phases := phase_pair (source k 0,wire k) tail tail (local_zero k) (by simp [tail,wire]) (by simp [tail,wire])
  rw [sweep,exact_schedule]
  change PrivatePairBatch.step (source k 0) (wire k) = _
  rw [merged_step _ _ _ _ phases.1 phases.2,outside_zero]
  simp [tail,finalPair]

theorem sweep_final (k : Nat) : sweep [0] (finalPair k) = [[(0,true)]] := by
  have away : 0 ≠ wire (k+1) := by unfold wire; omega
  have chosen : scheduled [0] (finalPair k) = [wire (k+1)] := by
    have nodup : (scheduled [0] (finalPair k)).Nodup := (PrivatePairBatch.schedule_nodup _).filter _
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup nodup (List.nodup_singleton _)).mpr
    intro v
    rw [List.mem_singleton]
    constructor
    · intro live
      obtain ⟨⟨inVars,_⟩,unlocked⟩ := (scheduled_exact ..).mp live
      obtain ⟨r,used,b,present⟩ := CNF.mem_vars.mp inVars
      simp only [finalPair,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · simp only [exitRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at present
        rcases present with eq | eq
        · exact eq.1
        · exfalso
          exact unlocked (by simp [eq.1])
      · exact congrArg Prod.fst (List.mem_singleton.mp present)
    · rintro rfl
      have inVars : wire (k+1) ∈ (finalPair k).vars :=
        CNF.mem_vars.mpr ⟨[(wire (k+1),true)],by simp [finalPair],true,by simp⟩
      refine (scheduled_exact ..).mpr ⟨⟨inVars,?_⟩,by simp [away.symm]⟩
      intro b
      cases b <;> simp [rowCount,finalPair,exitRow,away.symm]
  rw [sweep,chosen]
  change PrivatePairBatch.step (finalPair k) (wire (k+1)) = _
  have loc : BoundedPivot.localRows (finalPair k,wire (k+1)) =
      [(wire (k+1),false) :: [(0,true)],(wire (k+1),true) :: []] := by
    simp [BoundedPivot.localRows,BoundedPivot.endpoints,PairProjection.localRows,PairProjection.touches,finalPair,exitRow]
  have ext : BoundedPivot.outsideRows (finalPair k,wire (k+1)) = [] := by
    simp [BoundedPivot.outsideRows,BoundedPivot.endpoints,PairProjection.outsideRows,PairProjection.touches,finalPair,exitRow]
  have phases := phase_pair _ [] [(0,true)] loc (by simp) (by simp [away])
  rw [merged_step _ _ _ _ phases.1 phases.2,ext]
  rfl

theorem rounds_at (k m j : Nat) (within : j ≤ m) :
    (sweep [0])^[j] (source k m) = source (k+j) (m-j) := by
  induction j generalizing k m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply,sweep_succ,ih _ _ (by omega)]
      exact congrArg₂ source (by omega) (by omega)

theorem strict_until_boundary (m j : Nat) (within : j ≤ m) :
    scheduled [0] ((sweep [0])^[j] (source 0 m)) = [wire j] := by
  rw [rounds_at 0 m j within,Nat.zero_add,exact_schedule]

theorem reaches_boundary (k m : Nat) : (sweep [0])^[m+2] (source k m) = [[(0,true)]] := by
  rw [show m+2 = 2+m by omega,Function.iterate_add_apply,rounds_at k m m le_rfl,Nat.sub_self]
  change sweep [0] (sweep [0] (source (k+m) 0)) = _
  rw [sweep_zero,sweep_final]

theorem rounds_required (m j : Nat) (early : j < m+2) :
    scheduled [0] ((sweep [0])^[j] (source 0 m)) ≠ [] := by
  by_cases first : j ≤ m
  · rw [strict_until_boundary m j first]
    simp
  · have one : j = m+1 := by omega
    rw [one,Function.iterate_succ_apply',rounds_at 0 m m le_rfl,Nat.zero_add,Nat.sub_self,sweep_zero]
    intro done
    have fixed := (sweep_fixed_iff [0] _).mpr done
    rw [sweep_final] at fixed
    have len := congrArg List.length fixed
    simp [finalPair] at len

theorem close_chain (m : Nat) : close ([0],source 0 m) = [[(0,true)]] := by
  let n := (source 0 m).distinctVars.length
  have enough : m+2 ≤ n := by
    apply Nat.le_of_not_lt
    intro small
    exact rounds_required m n small (close_fixed ([0],source 0 m))
  have steps : n = (n-(m+2))+(m+2) := by omega
  have last : sweep [0] [[(0,true)]] = [[(0,true)]] := by decide +kernel
  change (sweep [0])^[n] (source 0 m) = _
  rw [steps,Function.iterate_add_apply,reaches_boundary,Function.iterate_fixed last]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure.Chain
