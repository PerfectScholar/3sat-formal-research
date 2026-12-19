import ResidualPhaseNeighbourhoodNormalizedLower

namespace CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

open Cslib.Logic.PL

private def oneGroup (fs : List (CNF Nat)) : Split := (([],[]),[(fs,[[]])])

private def advance (fs : List (CNF Nat)) (v : Nat) : List (CNF Nat) :=
  (restrictPool v [] fs).dedup

private theorem mem_advance {fs : List (CNF Nat)} {v : Nat} {r : CNF Nat} :
    r ∈ advance fs v ↔ ∃ f ∈ fs, ∃ b : Bool, r = f.restrict v b := by
  simp only [advance,List.mem_dedup,restrictPool,List.mem_flatMap,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨f,hf,h | h⟩
    · exact ⟨f,hf,false,h⟩
    · exact ⟨f,hf,true,h⟩
  · rintro ⟨f,hf,b,h⟩
    exact ⟨f,hf,by cases b <;> simp [h]⟩

private theorem advance_nonempty {fs : List (CNF Nat)} (ne : fs ≠ []) (v : Nat) : advance fs v ≠ [] := by
  cases fs with
  | nil => contradiction
  | cons f fs =>
    have seen : f.restrict v false ∈ advance (f :: fs) v :=
      mem_advance.mpr ⟨f,List.mem_cons_self,false,rfl⟩
    exact fun eq => List.not_mem_nil (eq ▸ seen)

private theorem project_oneGroup {fs : List (CNF Nat)} (ne : fs ≠ []) (v : Nat) :
    projectNormalized (oneGroup fs,v) = oneGroup (advance fs v) := by
  apply Prod.ext
  · rfl
  · unfold projectNormalized
    rw [normalize_groups]
    change regroup [(restrictPool v [] fs,[[]])] = _
    apply regroup_single
    · intro eq
      exact advance_nonempty ne v (by simp [advance,eq])
    · simp

private theorem run_oneGroup {fs : List (CNF Nat)} (ne : fs ≠ []) (order : List Nat) :
    runNormalized (oneGroup fs) order = oneGroup (order.foldl advance fs) := by
  induction order generalizing fs with
  | nil => rfl
  | cons v order ih =>
    rw [runNormalized,List.foldl_cons,List.foldl_cons,project_oneGroup ne,← runNormalized,
      ih (advance_nonempty ne v)]

private def advanceSet (fs : Finset (CNF Nat)) (v : Nat) : Finset (CNF Nat) :=
  fs.biUnion fun f => {f.restrict v false,f.restrict v true}

private theorem mem_advanceSet {r : CNF Nat} {fs : Finset (CNF Nat)} {v : Nat} :
    r ∈ advanceSet fs v ↔ ∃ f ∈ fs, ∃ b : Bool, r = f.restrict v b := by
  simp only [advanceSet,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨f,hf,h | h⟩
    · exact ⟨f,hf,false,h⟩
    · exact ⟨f,hf,true,h⟩
  · rintro ⟨f,hf,b,h⟩
    exact ⟨f,hf,by cases b <;> simp [h]⟩

private theorem advance_comm (v w : Nat) (fs : Finset (CNF Nat)) :
    advanceSet (advanceSet fs v) w = advanceSet (advanceSet fs w) v := by
  by_cases same : v = w
  · subst w; rfl
  ext r
  simp only [mem_advanceSet]
  constructor
  · rintro ⟨g,⟨f,hf,b,rfl⟩,c,eq⟩
    exact ⟨f.restrict w c,⟨f,hf,c,rfl⟩,b,eq.trans (Probe.restrict_comm f same b c)⟩
  · rintro ⟨g,⟨f,hf,c,rfl⟩,b,eq⟩
    exact ⟨f.restrict v b,⟨f,hf,b,rfl⟩,c,eq.trans (Probe.restrict_comm f (fun h => same h.symm) c b)⟩

private theorem fold_toFinset (order : List Nat) (fs : List (CNF Nat)) :
    (order.foldl advance fs).toFinset = order.foldl advanceSet fs.toFinset := by
  induction order generalizing fs with
  | nil => rfl
  | cons v order ih =>
    simp only [List.foldl_cons,ih]
    congr 1
    ext r
    simp only [List.mem_toFinset,mem_advance,mem_advanceSet]

private theorem fold_nodup (order : List Nat) {fs : List (CNF Nat)} (h : fs.Nodup) :
    (order.foldl advance fs).Nodup := by
  induction order generalizing fs with
  | nil => exact h
  | cons v order ih => exact ih (List.nodup_dedup _)

theorem normalized_exponential_of_perm (k : Nat) {order : List Nat} (perm : order.Perm (pivots k)) :
    leftCount (runNormalized (input k) order) = 2^k := by
  have old := normalized_exponential k
  change leftCount (runNormalized (oneGroup [formula k]) order) = _
  change leftCount (runNormalized (oneGroup [formula k]) (pivots k)) = _ at old
  rw [run_oneGroup (by simp)] at old ⊢
  have contents := perm.foldl_eq' (f := advanceSet) (fun v _ w _ => advance_comm v w) [formula k].toFinset
  rw [← fold_toFinset,← fold_toFinset] at contents
  have length := congrArg Finset.card contents
  rw [List.toFinset_card_of_nodup (fold_nodup _ (by simp)),
    List.toFinset_card_of_nodup (fold_nodup _ (by simp))] at length
  simpa only [oneGroup,leftCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
    length.trans (show ((pivots k).foldl advance [formula k]).length = 2^k from old)

end CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower.normalized_exponential_of_perm
