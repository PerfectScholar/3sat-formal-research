import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentRoute
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev ThickComponentId := Int×FieldInterval
abbrev ThickCountTable := List (ThickComponentId×Nat)

def thickComponentStates (tab : UnitFiberTable) : List ThickComponentId :=
  (tab.flatMap fun row=>row.2.map fun p=>(row.1,p)).dedup

def thickPointComponent (tab : UnitFiberTable) (radius : Nat) (q z : Int) : Option ThickComponentId :=
  (thickComponentTarget (unitFiberLookup tab q) (z-(radius:Int),z+(radius:Int)+1) 0).map fun p=>(q,p)

def thickRouteComponent (tab : UnitFiberTable) (v : JointPoint) (spin : Int) (k : ThickComponentId) :
    Option ThickComponentId :=
  let q := k.1+v.1*spin
  (thickComponentTarget (unitFiberLookup tab q) k.2 (v.2*spin)).map fun p=>(q,p)

theorem thick_point_component_exact {keys : List Int} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q z : Int}
    (actual : pointScore vs q z) :
    ∃ p∈radiusFiberList keys radius vs q,
      p.1+(radius:Int)≤z ∧ z≤p.2-1-(radius:Int) ∧
      thickPointComponent (unitFiberRunRadius keys radius vs) radius q z=some (q,p) := by
  obtain ⟨p,mem,lo,hi⟩ := radius_fiber_contains_actual keys radius vs cover actual
  let ps := radiusFiberList keys radius vs q
  let source : FieldInterval := (z-(radius:Int),z+(radius:Int)+1)
  have inside : p.1 ≤ source.1+0 ∧ source.2+0≤p.2 := by dsimp [source]; omega
  cases hit : thickComponentTarget ps source 0 with
  | none =>
    have bad := List.find?_eq_none.mp hit p mem
    simp at bad
    omega
  | some t =>
    have present := List.mem_of_find?_eq_some hit
    have bounds : t.1 ≤ source.1+0 ∧ source.2+0≤t.2 := by
      exact decide_eq_true_eq.mp (List.find?_some (p:=fun t : FieldInterval=>decide (t.1 ≤ source.1+0 ∧ source.2+0≤t.2)) hit)
    refine ⟨t,present,by dsimp [source] at bounds; omega,by dsimp [source] at bounds; omega,?_⟩
    unfold thickPointComponent
    change (thickComponentTarget ps source 0).map _=_
    rw [hit]
    rfl

theorem thick_point_component_member {keys : List Int} {radius : Nat} {vs : List JointPoint}
    {q z : Int} {k : ThickComponentId}
    (h : thickPointComponent (unitFiberRunRadius keys radius vs) radius q z=some k) :
    k.1=q ∧ k.2∈radiusFiberList keys radius vs q ∧
      k.2.1+(radius:Int)≤z ∧ z≤k.2.2-1-(radius:Int) := by
  unfold thickPointComponent at h
  cases hit : thickComponentTarget (unitFiberLookup (unitFiberRunRadius keys radius vs) q) (z-(radius:Int),z+(radius:Int)+1) 0 with
  | none => simp [hit] at h
  | some p =>
    have eq : (q,p)=k := by simpa [hit] using h
    subst k
    have bounds : p.1≤z-(radius:Int)+0 ∧ z+(radius:Int)+1+0≤p.2 :=
      decide_eq_true_eq.mp (List.find?_some (p:=fun t : FieldInterval=>decide
        (t.1≤z-(radius:Int)+0 ∧ z+(radius:Int)+1+0≤t.2)) hit)
    exact ⟨rfl,List.mem_of_find?_eq_some hit,by change p.1+_≤z; omega,
      by change z≤p.2-1-_; omega⟩

theorem thick_component_of_spin_shift {keys : List Int} {radius : Nat} {v : JointPoint} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues ((v::vs).map Prod.fst),q∈keys) {q z spin : Int}
    (actual : pointScore vs q z) (valid : SpinValue spin) :
    thickPointComponent (unitFiberRunRadius keys radius (v::vs)) radius (q+v.1*spin) (z+v.2*spin)=
      (thickPointComponent (unitFiberRunRadius keys radius vs) radius q z).bind
        (thickRouteComponent (unitFiberRunRadius keys radius (v::vs)) v spin) := by
  have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
    intro q h
    exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
  obtain ⟨p,pm,lo,hi,hp⟩ := thick_point_component_exact (radius:=radius) sub actual
  have move : (v.1*spin=0 ∧ v.2*spin=0) ∨ (v.1*spin=v.1 ∧ v.2*spin=v.2) ∨
      (v.1*spin= -v.1 ∧ v.2*spin= -v.2) := by
    rcases valid with rfl | rfl | rfl <;> simp
  have reach : pointScore (v::vs) (q+v.1*spin) (z+v.2*spin) := by
    apply (point_score_cons v vs _ _).mpr
    rcases valid with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by simpa using actual))
    · exact Or.inl (by simpa using actual)
    · exact Or.inr (Or.inl (by simpa using actual))
  obtain ⟨t,ht,inside⟩ := thick_component_target_exact cover pm move
  obtain ⟨a,am,al,ah,ha⟩ := thick_point_component_exact (radius:=radius) cover reach
  have tm : t∈radiusFiberList keys radius (v::vs) (q+v.1*spin) := List.mem_of_find?_eq_some ht
  have both := inside z lo hi
  have ordered := (unit_fiber_radius_thick_valid keys radius (v::vs) (q+v.1*spin)).2
  have eq : a=t := unit_interval_unique (x:=z+v.2*spin) ordered am tm ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  subst a
  rw [ha,hp]
  change some (q+v.1*spin,t)=(thickComponentTarget
    (unitFiberLookup (unitFiberRunRadius keys radius (v::vs)) (q+v.1*spin)) p (v.2*spin)).map _
  unfold radiusFiberList at ht
  rw [ht]
  rfl

theorem thick_component_states_mem {keys : List Int} {radius : Nat} {vs : List JointPoint}
    {q : Int} {p : FieldInterval} (mem : p∈radiusFiberList keys radius vs q) :
    (q,p)∈thickComponentStates (unitFiberRunRadius keys radius vs) := by
  unfold radiusFiberList unitFiberLookup at mem
  cases hit : (unitFiberRunRadius keys radius vs).find? (fun row=>row.1==q) with
  | none => simp [hit] at mem
  | some row =>
    have eq : row.1=q := beq_iff_eq.mp (List.find?_some (p:=fun row : Int×List FieldInterval=>row.1==q) hit)
    have present : row∈unitFiberRunRadius keys radius vs := List.mem_of_find?_eq_some hit
    have pm : p∈row.2 := by simpa [hit] using mem
    unfold thickComponentStates
    rw [List.mem_dedup]
    exact List.mem_flatMap.mpr ⟨row,present,List.mem_map.mpr ⟨p,pm,by rw [eq]⟩⟩

def thickSpinKey (keys : List Int) (radius : Nat) (rows : GridRows) (cs : SpinConditions)
    (s : Nat→Int) : Option ThickComponentId :=
  if localSpinConditions (gridCoarse rows) cs s then
    thickPointComponent (unitFiberRunRadius keys radius (gridFiberVectors rows)) radius
      (fieldRows (gridCoarse rows) s) (fieldRows (gridFine rows) s)
  else none

def thickSpinKeys (keys : List Int) (radius : Nat) (rows : GridRows) (cs : SpinConditions) :
    List (Option ThickComponentId) :=
  (labeledSpins (gridCoarse rows)).map (thickSpinKey keys radius rows cs)

def thickBranchKey (cs : SpinConditions) (d : GridRow) (tab : UnitFiberTable) (v : Int)
    (k : Option ThickComponentId) : Option ThickComponentId :=
  if spinAllows cs d.1 v then k.bind (thickRouteComponent tab d.2 v) else none

theorem thick_spin_key_branch {keys : List Int} {radius : Nat} {d : GridRow} {rows : GridRows}
    (away : d.1∉rows.map Prod.fst)
    (cover : ∀ q∈fieldValues ((gridFiberVectors (d::rows)).map Prod.fst),q∈keys)
    (cs : SpinConditions) (s : Nat→Int) (valid : Ternary s) {v : Int} (spin : SpinValue v) :
    thickSpinKey keys radius (d::rows) cs (updateSpin s d.1 v)=
      thickBranchKey cs d (unitFiberRunRadius keys radius (gridFiberVectors (d::rows))) v
        (thickSpinKey keys radius rows cs s) := by
  have ca : d.1∉(gridCoarse rows).map Prod.fst := by rwa [(perturb_labels rows).1]
  have fa : d.1∉(gridFine rows).map Prod.fst := by rwa [(perturb_labels rows).2.1]
  have c : fieldRows (gridCoarse (d::rows)) (updateSpin s d.1 v)=fieldRows (gridCoarse rows) s+d.2.1*v := by
    change d.2.1*updateSpin s d.1 v d.1+fieldRows (gridCoarse rows) (updateSpin s d.1 v)=_
    rw [field_agrees _ (zero_head_update (d:=(d.1,d.2.1)) ca s v)]
    simp [updateSpin,add_comm]
  have f : fieldRows (gridFine (d::rows)) (updateSpin s d.1 v)=fieldRows (gridFine rows) s+d.2.2*v := by
    change d.2.2*updateSpin s d.1 v d.1+fieldRows (gridFine rows) (updateSpin s d.1 v)=_
    rw [field_agrees _ (zero_head_update (d:=(d.1,d.2.2)) fa s v)]
    simp [updateSpin,add_comm]
  have cond : localSpinConditions (gridCoarse (d::rows)) cs (updateSpin s d.1 v)=
      (spinAllows cs d.1 v && localSpinConditions (gridCoarse rows) cs s) := by
    change (spinAllows cs d.1 (updateSpin s d.1 v d.1) &&
      localSpinConditions (gridCoarse rows) cs (updateSpin s d.1 v))=_
    rw [local_conditions_agree _ _ (zero_head_update (d:=(d.1,d.2.1)) ca s v)]
    simp [updateSpin]
  have shift := thick_component_of_spin_shift (radius:=radius) cover (grid_fiber_actual rows s valid) spin
  unfold thickSpinKey thickBranchKey
  rw [cond,c,f]
  cases spinAllows cs d.1 v <;> cases localSpinConditions (gridCoarse rows) cs s <;>
    simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,Option.bind_none]
  exact shift

theorem thick_spin_keys_cons {keys : List Int} {radius : Nat} {d : GridRow} {rows : GridRows}
    (away : d.1∉rows.map Prod.fst)
    (cover : ∀ q∈fieldValues ((gridFiberVectors (d::rows)).map Prod.fst),q∈keys)
    (cs : SpinConditions) :
    let tab := unitFiberRunRadius keys radius (gridFiberVectors (d::rows))
    let prev := thickSpinKeys keys radius rows cs
    thickSpinKeys keys radius (d::rows) cs=
      prev.map (thickBranchKey cs d tab 0)++prev.map (thickBranchKey cs d tab 1)++
        prev.map (thickBranchKey cs d tab (-1)) := by
  dsimp only
  let tab := unitFiberRunRadius keys radius (gridFiberVectors (d::rows))
  have eq (v : Int) (spin : SpinValue v) :
      (((labeledSpins (gridCoarse rows)).map (fun s=>updateSpin s d.1 v)).map
        (thickSpinKey keys radius (d::rows) cs))=
      (thickSpinKeys keys radius rows cs).map (thickBranchKey cs d tab v) := by
    unfold thickSpinKeys
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro s sm
    exact thick_spin_key_branch away cover cs s (labeled_spins_valid _ sm) spin
  unfold thickSpinKeys
  change ((((labeledSpins (gridCoarse rows)).map (fun s=>updateSpin s d.1 0))++
    ((labeledSpins (gridCoarse rows)).map (fun s=>updateSpin s d.1 1))++
    ((labeledSpins (gridCoarse rows)).map (fun s=>updateSpin s d.1 (-1)))).map
      (thickSpinKey keys radius (d::rows) cs))=_
  rw [List.map_append,List.map_append,eq 0 (by simp [SpinValue]),eq 1 (by simp [SpinValue]),
    eq (-1) (by simp [SpinValue])]
  rfl

theorem thick_spin_keys_supported {keys : List Int} {radius : Nat} {rows : GridRows}
    (cs : SpinConditions) {k : ThickComponentId} (h : some k∈thickSpinKeys keys radius rows cs) :
    k∈thickComponentStates (unitFiberRunRadius keys radius (gridFiberVectors rows)) := by
  obtain ⟨s,_,eq⟩ := List.mem_map.mp h
  unfold thickSpinKey at eq
  split at eq
  · obtain ⟨read,mem,_,_⟩ := thick_point_component_member eq
    rw [← read] at mem
    exact thick_component_states_mem mem
  · contradiction

#print axioms thick_component_of_spin_shift
#print axioms thick_spin_keys_cons
#print axioms thick_spin_keys_supported

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

