import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCount

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def thickCountLookup (tab : ThickCountTable) (k : ThickComponentId) : Nat :=
  ((tab.find? fun e=>e.1==k).map Prod.snd).getD 0

def thickCountStart (tab : UnitFiberTable) (radius : Nat) : ThickCountTable :=
  (thickComponentStates tab).map fun k=>(k,if thickPointComponent tab radius 0 0==some k then 1 else 0)

def thickBranchCount (cs : SpinConditions) (d : GridRow) (tab : UnitFiberTable) (v : Int)
    (prev : ThickCountTable) (k : ThickComponentId) : Nat :=
  (prev.map fun row=>if thickBranchKey cs d tab v (some row.1)==some k then row.2 else 0).sum

def thickCountStep (cs : SpinConditions) (d : GridRow) (tab : UnitFiberTable) (prev : ThickCountTable) :
    ThickCountTable :=
  (thickComponentStates tab).map fun k=>(k,thickBranchCount cs d tab 0 prev k+
    thickBranchCount cs d tab 1 prev k+thickBranchCount cs d tab (-1) prev k)

def thickCountRun (keys : List Int) (radius : Nat) (cs : SpinConditions) : GridRows→ThickCountTable
  | []=>thickCountStart (unitFiberRunRadius keys radius []) radius
  | d::rows=>thickCountStep cs d (unitFiberRunRadius keys radius (gridFiberVectors (d::rows)))
      (thickCountRun keys radius cs rows)

private theorem route_single_sum (states : List ThickComponentId) (unique : states.Nodup)
    (f : Option ThickComponentId→Option ThickComponentId) (k a : ThickComponentId)
    (mem : a∈states) :
    (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0).sum=
      if f (some a)==some k then 1 else 0 := by
  induction states with
  | nil => contradiction
  | cons d states ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · have zero : (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0).sum=0 := by
        have eq : (states.map fun t=>if f (some t)==some k then (if some t==some a then 1 else 0) else 0)=
            states.map (fun _=>0) := by
          apply List.map_congr_left
          intro t h
          have ne : t≠a := by
            intro same
            exact away (same ▸ h)
          simp [ne]
        rw [eq,List.sum_map_zero]
      rw [List.map_cons,List.sum_cons,zero]
      simp
    · have ne : d≠a := by
        intro eq
        exact away (eq.symm ▸ mem)
      have zero : (if f (some d)==some k then (if some d==some a then 1 else 0) else 0)=0 := by simp [ne]
      rw [List.map_cons,List.sum_cons,zero,zero_add,ih nd mem]

theorem thick_histogram_push (states : List ThickComponentId) (unique : states.Nodup)
    (f : Option ThickComponentId→Option ThickComponentId) (empty : f none=none)
    (xs : List (Option ThickComponentId))
    (support : ∀ a,some a∈xs→a∈states) (k : ThickComponentId) :
    (xs.map f).count (some k)=
      (states.map fun a=>if f (some a)==some k then xs.count (some a) else 0).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    cases a with
    | none =>
      simp [empty,tail]
    | some a =>
      have mem := support a List.mem_cons_self
      simp only [List.map_cons,List.count_cons]
      have split : (fun t : ThickComponentId=>if f (some t)==some k then
            xs.count (some t)+(if some a==some t then 1 else 0) else 0)=
          fun t=>(if f (some t)==some k then (if some t==some a then 1 else 0) else 0)+
            (if f (some t)==some k then xs.count (some t) else 0) := by
        funext t
        by_cases g : f (some t)==some k
        · by_cases eq : a=t
          · simp [g,eq,Nat.add_comm]
          · simp [g,eq,Ne.symm eq]
        · simp [g]
      -- count_cons adds the test for the new occurrence.
      rw [split,List.sum_map_add,route_single_sum states unique f k a mem,← tail]
      omega

theorem thick_branch_count_histogram (states : List ThickComponentId) (unique : states.Nodup)
    (xs : List (Option ThickComponentId)) (support : ∀ a,some a∈xs→a∈states)
    (cs : SpinConditions) (d : GridRow) (tab : UnitFiberTable) (v : Int) (k : ThickComponentId) :
    thickBranchCount cs d tab v (states.map fun a=>(a,xs.count (some a))) k=
      (xs.map (thickBranchKey cs d tab v)).count (some k) := by
  unfold thickBranchCount
  rw [List.map_map]
  exact (thick_histogram_push states unique (thickBranchKey cs d tab v)
      (by simp [thickBranchKey]) xs support k).symm

theorem thick_count_run_exact_table {keys : List Int} {radius : Nat} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) (cs : SpinConditions) :
    thickCountRun keys radius cs rows=
      (thickComponentStates (unitFiberRunRadius keys radius (gridFiberVectors rows))).map
        (fun k=>(k,(thickSpinKeys keys radius rows cs).count (some k))) := by
  induction rows with
  | nil =>
    simp only [thickCountRun,thickCountStart,gridFiberVectors,thickSpinKeys,gridCoarse,labeledSpins,List.map_cons,
      List.map_nil,List.count_cons,List.count_nil]
    apply List.map_congr_left
    intro k _
    change (k,if thickPointComponent (unitFiberRunRadius keys radius []) radius 0 0==some k then 1 else 0)=
      (k,0+(if thickSpinKey keys radius [] cs (fun _=>0)==some k then 1 else 0))
    simp [thickSpinKey,gridCoarse,gridFiberVectors,localSpinConditions,gridFine,fieldRows]
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [thickCountRun,ih nd.2 sub]
    unfold thickCountStep
    apply List.map_congr_left
    intro k _
    let states := thickComponentStates (unitFiberRunRadius keys radius (gridFiberVectors rows))
    let xs := thickSpinKeys keys radius rows cs
    let tab := unitFiberRunRadius keys radius (gridFiberVectors (d::rows))
    have nds : states.Nodup := List.nodup_dedup _
    have support : ∀ a,some a∈xs→a∈states := fun _ h=>thick_spin_keys_supported cs h
    change (k,thickBranchCount cs d tab 0 (states.map fun a=>(a,xs.count (some a))) k+
      thickBranchCount cs d tab 1 (states.map fun a=>(a,xs.count (some a))) k+
      thickBranchCount cs d tab (-1) (states.map fun a=>(a,xs.count (some a))) k)=_
    rw [thick_branch_count_histogram states nds xs support,thick_branch_count_histogram states nds xs support,
      thick_branch_count_histogram states nds xs support,thick_spin_keys_cons nd.1 cover cs,
      List.count_append,List.count_append]

theorem thick_count_lookup_map (states : List ThickComponentId) (f : ThickComponentId→Nat) (k : ThickComponentId) :
    thickCountLookup (states.map fun a=>(a,f a)) k=if k∈states then f k else 0 := by
  induction states with
  | nil => simp [thickCountLookup]
  | cons a states ih =>
    by_cases eq : a=k
    · subst a
      simp [thickCountLookup]
    · have ne : (a==k)=false := by simp [eq]
      simp only [thickCountLookup,List.map_cons,List.find?_cons,ne,List.mem_cons,Ne.symm eq,false_or] at ih ⊢
      exact ih

theorem thick_count_run_exact {keys : List Int} {radius : Nat} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) (cs : SpinConditions)
    (k : ThickComponentId) :
    thickCountLookup (thickCountRun keys radius cs rows) k=
      (thickSpinKeys keys radius rows cs).count (some k) := by
  rw [thick_count_run_exact_table unique cover cs,thick_count_lookup_map]
  split
  · rfl
  · rename_i away
    rw [List.count_eq_zero.mpr (fun h=>away (thick_spin_keys_supported cs h))]

theorem thick_count_run_row_bound {keys : List Int} {radius : Nat} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) (cs : SpinConditions)
    {e : ThickComponentId×Nat} (mem : e∈thickCountRun keys radius cs rows) : e.2≤3^rows.length := by
  rw [thick_count_run_exact_table unique cover cs] at mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  have bound := List.count_le_length (a:=some k) (l:=thickSpinKeys keys radius rows cs)
  simpa [thickSpinKeys,labeled_spins_length,gridCoarse] using bound

#print axioms thick_histogram_push
#print axioms thick_count_run_exact
#print axioms thick_count_run_row_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

