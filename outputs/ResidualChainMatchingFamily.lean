import ResidualChainMatching

/-! Raw recognition of the full rectangular allocation family with renamed variables. -/
namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL
open SemanticSupport.ChoiceMatching (Choice Matchable palette decideMatch_exact capacity)

set_option maxHeartbeats 500000

abbrev Names := Nat → Nat → Nat

def steps (m n : Nat) (carrier ticket : Names) : List Edge :=
  (List.range m).flatMap fun i => (List.range n).map fun j =>
    (carrier i j,ticket i j,carrier i (j+1))

def collisions (m n : Nat) (ticket : Names) : CNF Nat :=
  (List.range n).flatMap fun j => (List.range m).flatMap fun i =>
    ((List.range m).filter (fun i' => decide (i < i'))).map fun i' =>
      [(ticket i j,false),(ticket i' j,false)]

def family (m n : Nat) (carrier ticket : Names) : CNF Nat :=
  (List.range m).map (fun i => [(carrier i 0,true)]) ++
    (List.range m).map (fun i => [(carrier i n,false)]) ++
    (steps m n carrier ticket).map sourceClause ++ collisions m n ticket

def DistinctCarrier (m n : Nat) (carrier : Names) : Prop :=
  ∀ i < m, ∀ j ≤ n, ∀ i' < m, ∀ j' ≤ n, carrier i j = carrier i' j' → i = i' ∧ j = j'

private theorem collisions_edges (m n : Nat) (ticket : Names) :
    (collisions m n ticket).filterMap readEdge = [] := by
  simp [collisions,List.filterMap_flatMap,List.filterMap_map,Function.comp_def,readEdge]

private theorem collisions_units (b : Bool) (m n : Nat) (ticket : Names) :
    (collisions m n ticket).filterMap (readUnit b) = [] := by
  simp [collisions,List.filterMap_flatMap,List.filterMap_map,Function.comp_def,readUnit]

theorem family_network (m n : Nat) (carrier ticket : Names) :
    network (family m n carrier ticket) =
      (steps m n carrier ticket,(List.range m).map fun i => carrier i n) := by
  apply Prod.ext
  · simp [network,family,List.filterMap_append,List.filterMap_map,Function.comp_def,readEdge,
      collisions_edges,sourceClause]
  · simp [network,family,List.filterMap_append,List.filterMap_map,Function.comp_def,readUnit,
      sourceClause,collisions_units]

theorem family_roots (m n : Nat) (carrier ticket : Names) :
    roots (family m n carrier ticket) = (List.range m).map fun i => carrier i 0 := by
  simp [roots,family,List.filterMap_append,List.filterMap_map,Function.comp_def,readUnit,
    sourceClause,collisions_units]

private theorem next_on_chain {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier)
    {i j : Nat} (hi : i < m) (hj : j < n) :
    next (network (family m n carrier ticket)) (carrier i j) = some (carrier i j,ticket i j,carrier i (j+1)) := by
  rw [family_network,next]
  have present : (carrier i j,ticket i j,carrier i (j+1)) ∈ steps m n carrier ticket :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  cases h : (steps m n carrier ticket).find? (fun e => e.1 == carrier i j) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) _ present (beq_self_eq_true _))
  | some e =>
    obtain ⟨i',hi',members⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    obtain ⟨j',hj',rfl⟩ := List.mem_map.mp members
    have key : (carrier i' j' == carrier i j) = true :=
      List.find?_some (p := fun e : Edge => e.1 == carrier i j) h
    obtain ⟨rfl,rfl⟩ := distinct i' (List.mem_range.mp hi') j' (List.mem_range.mp hj').le
      i hi j hj.le (beq_iff_eq.mp key)
    rfl

private def trail (ticket : Names) (i j : Nat) : List Nat := ((List.range j).map (ticket i)).reverse

private theorem trail_succ (ticket : Names) (i j : Nat) :
    trail ticket i (j+1) = ticket i j :: trail ticket i j := by
  simp [trail,List.range_succ]

private theorem at_chain_step {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier)
    {i j : Nat} (hi : i < m) (hj : j < n) :
    walkStep (network (family m n carrier ticket)) (carrier i j,trail ticket i j) =
      (carrier i (j+1),trail ticket i (j+1)) := by
  have noStop : (network (family m n carrier ticket)).2.contains (carrier i j) = false := by
    apply Bool.eq_false_of_not_eq_true
    rw [List.contains_iff_mem,family_network]
    rintro seen
    obtain ⟨i',hi',eq⟩ := List.mem_map.mp seen
    have same := (distinct i' (List.mem_range.mp hi') n le_rfl i hi j hj.le eq).2
    omega
  simp only [walkStep,noStop,Bool.false_eq_true,ite_false,next_on_chain distinct hi hj,
    Option.map_some,Option.getD_some,trail_succ]

private theorem at_chain_end {m n : Nat} {carrier ticket : Names} {i : Nat} (hi : i < m) :
    walkStep (network (family m n carrier ticket)) (carrier i n,trail ticket i n) =
      (carrier i n,trail ticket i n) := by
  have stop : (network (family m n carrier ticket)).2.contains (carrier i n) = true := by
    rw [List.contains_iff_mem,family_network]
    exact List.mem_map_of_mem (List.mem_range.mpr hi)
  simp only [walkStep,stop,ite_true]

theorem family_demandOf {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier)
    {i : Nat} (hi : i < m) :
    demandOf (network (family m n carrier ticket)) (carrier i 0) = some (trail ticket i n) := by
  let ns := network (family m n carrier ticket)
  let w := walkStep ns
  let endState : Walk := (carrier i n,trail ticket i n)
  have before (j : Nat) (hj : j ≤ n) : w^[j] (carrier i 0,[]) = (carrier i j,trail ticket i j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact at_chain_step distinct hi (by omega)
  have after (k : Nat) : w^[k] endState = endState := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      exact at_chain_end hi
  have size : ns.1.length = m * n := by
    unfold ns
    rw [family_network]
    simp [steps,List.length_flatMap,List.sum_replicate]
  have plenty : n ≤ ns.1.length := by
    rw [size]
    have pos : 1 ≤ m := by omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n pos
  have final : walk ns (carrier i 0) = endState := by
    change w^[ns.1.length] (carrier i 0,[]) = _
    rw [← Nat.sub_add_cancel plenty,Function.iterate_add_apply,before n le_rfl,after]
  have stop : ns.2.contains (carrier i n) = true := by
    unfold ns
    rw [List.contains_iff_mem,family_network]
    exact List.mem_map_of_mem (List.mem_range.mpr hi)
  change (if ns.2.contains (walk ns (carrier i 0)).1 then some (walk ns (carrier i 0)).2 else none) = _
  rw [final]
  simp only [endState,stop,ite_true]

theorem family_demands {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier) :
    demands (family m n carrier ticket) = (List.range m).map fun i => trail ticket i n := by
  unfold demands
  rw [family_roots,List.filterMap_map]
  simp only [Function.comp_def]
  have localRead : ∀ i ∈ List.range m,
      demandOf (network (family m n carrier ticket)) (carrier i 0) = some (trail ticket i n) :=
    fun i h => family_demandOf distinct (List.mem_range.mp h)
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr localRead

private theorem posted_clash {m n : Nat} {carrier ticket : Names} {i i' j : Nat}
    (hi : i < m) (hi' : i' < m) (other : i ≠ i') (hj : j < n) :
    clash (family m n carrier ticket) (ticket i j) (ticket i' j) = true := by
  have posted {p q : Nat} (hp : p < m) (hq : q < m) (order : p < q) :
      [(ticket p j,false),(ticket q j,false)] ∈ family m n carrier ticket := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_flatMap.mpr
      ⟨p,List.mem_range.mpr hp,List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hq,decide_eq_true order⟩)⟩⟩
  apply Bool.or_eq_true_iff.mpr
  rcases Nat.lt_or_gt_of_ne other with prior | later
  · exact .inl (List.contains_iff_mem.mpr (posted hi hi' prior))
  · exact .inr (List.contains_iff_mem.mpr (posted hi' hi later))

private theorem zip_trails {m n : Nat} {carrier ticket : Names} {i i' : Nat}
    (hi : i < m) (hi' : i' < m) (other : i ≠ i') :
    ((trail ticket i n).zip (trail ticket i' n)).all
      (fun e => clash (family m n carrier ticket) e.1 e.2) = true := by
  apply List.all_eq_true.mpr
  intro p used
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp used
  have index : k < n := by simpa [trail,List.length_zip] using hk
  rw [List.getElem_zip]
  simp only [trail,List.getElem_reverse,List.getElem_map,List.length_map,List.length_range,List.getElem_range]
  exact posted_clash hi hi' other (by omega)

theorem family_aligned {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier) :
    aligned (family m n carrier ticket) (demands (family m n carrier ticket)) = true := by
  rw [family_demands distinct]
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
  obtain ⟨hi,ha'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
  obtain ⟨hj,hb'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
  by_cases same : a.2 = b.2
  · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr same))
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [← ha',← hb']
    simp only [List.getElem_map,List.getElem_range]
    exact zip_trails (by simpa using hi) (by simpa using hj) same

private theorem palette_bound {ds : Demands} {n : Nat} (wide : ∀ xs ∈ ds,xs.length ≤ n) :
    (palette (allocation ds)).length ≤ n := by
  have subset : (palette (allocation ds)).toFinset ⊆ ((List.range n).map slot).toFinset := by
    intro c hc
    obtain ⟨r,hr,contained⟩ := List.mem_flatten.mp (List.mem_dedup.mp (List.mem_toFinset.mp hc))
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp contained
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr ((List.mem_range.mp hj).trans_le (wide xs hxs))))
  have size := Finset.card_le_card subset
  have unique : (palette (allocation ds)).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup unique] at size
  exact size.trans (by simpa using List.toFinset_card_le ((List.range n).map slot))

theorem family_rejects {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier)
    (crowded : n < m) : reject (family m n carrier ticket) = true := by
  have no : ¬ Matchable (allocation (demands (family m n carrier ticket))) := by
    rw [family_demands distinct]
    let ds := (List.range m).map fun i => trail ticket i n
    intro matched
    have size : (allocation ds).length = m := by simp [allocation,ds]
    have cap : (palette (allocation ds)).length ≤ n := palette_bound (fun r h => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp [trail])
    exact (Nat.not_le.mpr crowded) (size ▸ (capacity matched).trans cap)
  have rejects : SemanticSupport.ChoiceMatching.decideMatch (allocation (demands (family m n carrier ticket))) = false :=
    Bool.eq_false_of_not_eq_true fun decide => no ((decideMatch_exact _).mp decide)
  simp [reject,family_aligned distinct,rejects]

end CanonicalResidual.ChainMatching
