import ResidualPhaseChoiceDecision

/-! Shared two-input selections, and a three-input boundary on a ternary instance. -/
namespace CanonicalResidual.PhaseJoin.Choice

open Cslib.Logic.PL

private def guarded (v : Nat) : Factor :=
  ([[(v,true),(0,false),(1,false)],[(v,false),(0,true),(2,true)],[(v,false),(1,true),(2,true)]],[[]])

def family (n : Nat) : Network := (List.range n).map fun i => guarded (i+3)

private theorem guarded_names (i v : Nat) : v ∈ Bucket.factorNames (guarded (i+3)) ↔
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = i+3 := by
  simp [Bucket.factorNames,guarded,CNF.vars]
  tauto

private theorem family_rows {n : Nat} {r : Clause Nat} (seen : r ∈ allRows (family n)) :
    ∃ j < n, r = [(j+3,true),(0,false),(1,false)] ∨
      r = [(j+3,false),(0,true),(2,true)] ∨ r = [(j+3,false),(1,true),(2,true)] := by
  obtain ⟨g,used,source⟩ := List.mem_flatMap.mp seen
  obtain ⟨j,present,rfl⟩ := List.mem_map.mp used
  exact ⟨j,List.mem_range.mp present,by simpa [guarded] using source⟩

private theorem guards_suffice (n i : Nat) (x y : Bool) :
    retains ((family n,i+3),(0,1)) x y (x && y) = true := by
  apply List.all_eq_true.mpr
  intro r seen
  obtain ⟨j,_,rfl | rfl | rfl⟩ := family_rows seen
  all_goals cases x <;> cases y <;> simp [freeOf,guardHit]

theorem family_accepts (n i : Nat) : accepts ((family n,i+3),(0,1)) = true := by
  have permitted (x y : Bool) : covers ((family n,i+3),(0,1)) x y = true := by
    have kept := guards_suffice n i x y
    cases x <;> cases y <;> simp_all [covers,safeAt]
  simp [accepts,permitted]

private theorem written_of_offer {net : Network} {v : Nat} (live : v ∈ Bucket.names net)
    (possible : offer (net,v) ≠ []) : v ∈ Gate.writes (discover net) := by
  rcases offer_shape (net,v) with empty | ⟨g,one,eq,_⟩
  · exact (possible empty).elim
  · apply List.mem_map.mpr
    exact ⟨g,List.mem_flatMap.mpr
      ⟨v,(List.mem_insertionSort _).mpr live,by simp [one]⟩,eq⟩

private theorem offer_available {q : Bucket.Query} {p : Gate.Ports}
    (mem : p ∈ Gate.pairs (Bucket.names q.1)) (hit : accepts (q,p) = true) : offer q ≠ [] := by
  have chooseExists : choose q ≠ none := fun eq => (List.find?_eq_none.mp eq _ mem) hit
  unfold offer
  split
  · simp
  split
  · simp
  cases selected : choose q with
  | none => exact (chooseExists selected).elim
  | some port => simp

private theorem name_on_copy {n i v : Nat} (has : i < n)
    (member : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = i+3) : v ∈ Bucket.names (family n) :=
  Bucket.mem_names.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr has),(guarded_names i v).mpr member⟩

theorem family_writes {n i : Nat} (active : i < n) : i+3 ∈ Gate.writes (discover (family n)) := by
  have left : 0 ∈ Bucket.names (family n) := name_on_copy active (by simp)
  have right : 1 ∈ Bucket.names (family n) := name_on_copy active (by simp)
  have pivot : i+3 ∈ Bucket.names (family n) := name_on_copy active (by simp)
  have pair : (0,1) ∈ Gate.pairs (Bucket.names (family n)) :=
    List.mem_flatMap.mpr ⟨0,left,List.mem_map_of_mem right⟩
  exact written_of_offer pivot (offer_available pair (family_accepts n i))

private theorem family_writes_switch {n : Nat} (live : 2 ∈ Bucket.names (family n)) :
    2 ∈ Gate.writes (discover (family n)) := by
  have pure : pureAt (family n,2) true = true := by
    apply List.all_eq_true.mpr
    intro r source
    obtain ⟨i,_,rfl | rfl | rfl⟩ := family_rows source
    all_goals simp [freeOf]
  apply written_of_offer live
  by_cases low : pureAt (family n,2) false = true <;> simp [offer,pure,low]

theorem family_at_most_two (n : Nat) : (remaining (family n)).length ≤ 2 := by
  have subset : (remaining (family n)).toFinset ⊆ Finset.range 2 := by
    intro v membership
    obtain ⟨live,unwritten⟩ := mem_remaining.mp (List.mem_toFinset.mp membership)
    obtain ⟨g,used,scope⟩ := Bucket.mem_names.mp live
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp used
    rcases (guarded_names i v).mp scope with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact (unwritten (family_writes_switch live)).elim
    · exact (unwritten (family_writes (List.mem_range.mp inside))).elim
  have uniq : (remaining (family n)).Nodup := (List.nodup_dedup _).filter _
  have size := Finset.card_le_card subset
  rwa [List.toFinset_card_of_nodup uniq,Finset.card_range] at size

theorem family_decided (n : Nat) : (solve 2 (family n)).isSome = true := by
  simp [solve,family_at_most_two n]

private theorem open_models (n : Nat) (a : Nat → Bool) (left : a 0 = false) (switched : a 2 = true) :
    eval (family n) a = true := by
  apply List.all_eq_true.mpr
  intro g source
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp source
  simp [evalFactor,guarded,CNF.eval,Clause.eval,Literal.eval,left,switched]

theorem family_not_forced (n i : Nat) (f : (Nat → Bool) → Bool)
    (same : ∀ a b, (∀ v, v ≠ i+3 → a v = b v) → f a = f b) :
    ¬ ∀ a, eval (family n) a = true → a (i+3) = f a := by
  intro forced
  let a (v : Nat) := v == 2
  let b := Function.update a (i+3) true
  have modelA := open_models n a (by decide) (by decide)
  have modelB := open_models n b (by simp [b,a]) (by simp [b,a])
  have agreement := same a b (fun v off => (Function.update_of_ne off true a).symm)
  have low : a (i+3) = false := by simp [a]
  have high : b (i+3) = true := by simp [b]
  have bad := (high.symm.trans (forced b modelB)).trans (agreement.symm.trans ((forced a modelA).symm.trans low))
  cases bad

set_option maxHeartbeats 4000000 in
theorem family_sat : solve 2 (family 5) = some true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem family_unsat : solve 2 (Alias.frameOfRow [(0,true)] :: Alias.frameOfRow [(1,true)] ::
    Alias.frameOfRow [(7,false)] :: family 5) = some false := by decide +kernel

private def guardedModel (s : Bool × Bool × Bool) (v : Nat) : Bool :=
  if v == 0 then s.1 else if v == 1 then s.2.1 else if v == 2 then s.2.2 else s.1 && s.2.1

set_option maxHeartbeats 1500000 in
theorem family_no_unary_choice : ∀ u : Fin 3, ∀ low high : Bool, ∃ s : Bool × Bool × Bool,
    eval (family 1) (guardedModel s) = true ∧ eval (family 1)
      (Function.update (guardedModel s) 3 (if guardedModel s u then high else low)) = false := by
  decide +kernel

private def majority : Network := Alias.ofCNF
  [[(3,true),(0,false),(1,false)],[(3,true),(0,false),(2,false)],[(3,true),(1,false),(2,false)],
   [(3,false),(0,true),(1,true)],[(3,false),(0,true),(2,true)],[(3,false),(1,true),(2,true)]]

private def majorityModel (s : Bool × Bool × Bool) (v : Nat) : Bool :=
  if v == 0 then s.1 else if v == 1 then s.2.1 else if v == 2 then s.2.2 else
    (s.1 && s.2.1) || (s.1 && s.2.2) || (s.2.1 && s.2.2)

set_option maxHeartbeats 4000000 in
theorem majority_no_two_inputs : ∀ u w : Fin 3, ∀ t : Gate.Table, ∃ s : Bool × Bool × Bool,
    eval majority (majorityModel s) = true ∧
      eval majority (Function.update (majorityModel s) 3 (Gate.read t (majorityModel s u) (majorityModel s w))) = false := by
  decide +kernel

theorem majority_no_move : discover majority = [] := by decide +kernel

theorem majority_declines : solve 3 majority = none := by decide +kernel

end CanonicalResidual.PhaseJoin.Choice

#print axioms CanonicalResidual.PhaseJoin.Choice.family_decided
#print axioms CanonicalResidual.PhaseJoin.Choice.family_not_forced
#print axioms CanonicalResidual.PhaseJoin.Choice.family_sat
#print axioms CanonicalResidual.PhaseJoin.Choice.family_unsat
#print axioms CanonicalResidual.PhaseJoin.Choice.family_no_unary_choice
#print axioms CanonicalResidual.PhaseJoin.Choice.majority_no_two_inputs
#print axioms CanonicalResidual.PhaseJoin.Choice.majority_no_move
#print axioms CanonicalResidual.PhaseJoin.Choice.majority_declines
