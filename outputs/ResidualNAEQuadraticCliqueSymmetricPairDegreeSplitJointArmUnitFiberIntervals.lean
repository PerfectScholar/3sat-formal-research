import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverWidth
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickIntervals

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def unitIntervalContains (p : FieldInterval) (x : Int) : Prop := p.1≤x ∧ x<p.2

def unitIntervalUnion (ps : List FieldInterval) (x : Int) : Prop :=
  ∃ p∈ps,unitIntervalContains p x

theorem unit_interval_hull (p q : FieldInterval) (hp : ¬p.2<q.1) (hq : ¬q.2<p.1) (x : Int) :
    unitIntervalContains (intervalHull p q) x↔unitIntervalContains p x ∨ unitIntervalContains q x := by
  unfold unitIntervalContains intervalHull
  simp only [min_le_iff,lt_max_iff]
  omega

theorem unit_interval_insert (p : FieldInterval) (ps : List FieldInterval) (x : Int) :
    unitIntervalUnion (insertFieldInterval p ps) x↔unitIntervalContains p x ∨ unitIntervalUnion ps x := by
  induction ps generalizing p with
  | nil => simp [insertFieldInterval,unitIntervalUnion]
  | cons q qs ih =>
    unfold insertFieldInterval
    by_cases left : p.2<q.1
    · simp [left,unitIntervalUnion,List.mem_cons,or_and_right,exists_or]
    · rw [ite_eq_right left]
      by_cases right : q.2<p.1
      · rw [ite_eq_left right]
        have one (a : FieldInterval) (as : List FieldInterval) :
          unitIntervalUnion (a::as) x↔unitIntervalContains a x ∨ unitIntervalUnion as x := by
          simp [unitIntervalUnion,List.mem_cons,or_and_right,exists_or]
        rw [one,one,ih]
        tauto
      · rw [ite_eq_right right,ih,unit_interval_hull p q left right]
        simp [unitIntervalUnion,List.mem_cons,or_and_right,exists_or,or_assoc]

theorem unit_interval_normalize (ps : List FieldInterval) (x : Int) :
    unitIntervalUnion (normalizeFieldIntervals ps) x↔unitIntervalUnion ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [normalizeFieldIntervals,unit_interval_insert,ih]
    simp [unitIntervalUnion,List.mem_cons,or_and_right,exists_or]

theorem unit_interval_shift (w : Int) (ps : List FieldInterval) (x : Int) :
    unitIntervalUnion (shiftFieldIntervals w ps) x↔unitIntervalUnion ps (x-w) := by
  unfold unitIntervalUnion shiftFieldIntervals
  constructor
  · rintro ⟨p,hp,read⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q,hq,by unfold unitIntervalContains at *; omega⟩
  · rintro ⟨p,hp,read⟩
    exact ⟨(p.1+w,p.2+w),List.mem_map_of_mem hp,by unfold unitIntervalContains at *; omega⟩

theorem unit_interval_append (ps qs : List FieldInterval) (x : Int) :
    unitIntervalUnion (ps++qs) x↔unitIntervalUnion ps x ∨ unitIntervalUnion qs x := by
  simp [unitIntervalUnion,List.mem_append,or_and_right,exists_or]

abbrev UnitFiberTable := List (Int×List FieldInterval)

def unitFiberTable (keys : List Int) (f : Int→List FieldInterval) : UnitFiberTable :=
  keys.map fun q=>(q,f q)

def unitFiberLookup (table : UnitFiberTable) (q : Int) : List FieldInterval :=
  ((table.find? fun row=>row.1==q).map Prod.snd).getD []

theorem unit_fiber_lookup_table (keys : List Int) (f : Int→List FieldInterval) (q : Int) :
    unitFiberLookup (unitFiberTable keys f) q=if q∈keys then f q else [] := by
  induction keys with
  | nil => simp [unitFiberLookup,unitFiberTable]
  | cons k keys ih =>
    by_cases eq : k=q
    · subst k
      simp [unitFiberLookup,unitFiberTable]
    · have neq : (k==q)=false := by simp [eq]
      simp only [unitFiberTable,List.map_cons,unitFiberLookup,List.find?_cons,neq,
        List.mem_cons,Ne.symm eq,false_or] at ih ⊢
      exact ih

def unitFiberStart (keys : List Int) : UnitFiberTable :=
  unitFiberTable keys fun q=>if q=0 then [(0,1)] else []

def unitFiberUpdate (keys : List Int) (v : JointPoint) (table : UnitFiberTable) : UnitFiberTable :=
  unitFiberTable keys fun q=>normalizeFieldIntervals
    (unitFiberLookup table q++shiftFieldIntervals v.2 (unitFiberLookup table (q-v.1))++
      shiftFieldIntervals (-v.2) (unitFiberLookup table (q+v.1)))

def unitFiberRun (keys : List Int) : List JointPoint→UnitFiberTable
  | [] => unitFiberStart keys
  | v::vs => unitFiberUpdate keys v (unitFiberRun keys vs)

theorem unit_fiber_run_exact (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (q x : Int) :
    unitIntervalUnion (unitFiberLookup (unitFiberRun keys vs) q) x↔pointScore vs q x := by
  induction vs generalizing q x with
  | nil =>
    rw [unitFiberRun,unitFiberStart,unit_fiber_lookup_table]
    by_cases zero : q=0
    · subst q
      have mem := cover 0 (by simp [fieldValues])
      simp [mem,unitIntervalUnion,unitIntervalContains,pointScore,jointPoints]
      omega
    · by_cases mem : q∈keys <;> simp [mem,zero,unitIntervalUnion,pointScore,jointPoints]
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [unitFiberRun,unitFiberUpdate,unit_fiber_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem,unit_interval_normalize,unit_interval_append,unit_interval_append,
        unit_interval_shift,unit_interval_shift,ih sub,ih sub,ih sub,point_score_cons]
      simp only [sub_neg_eq_add]
      tauto
    · rw [ite_eq_right mem]
      exact ⟨fun h=>False.elim (by simp [unitIntervalUnion] at h),fun h=>False.elim (mem (cover q (point_score_key _ h)))⟩

theorem unit_fiber_run_valid (keys : List Int) (vs : List JointPoint) (q : Int) :
    intervalListValid 1 (unitFiberLookup (unitFiberRun keys vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [unitFiberRun,unitFiberStart,unit_fiber_lookup_table]
    by_cases zero : q=0
    · subst q
      by_cases mem : (0:Int)∈keys <;> simp [mem,intervalListValid]
    · by_cases mem : q∈keys <;> simp [mem,zero,intervalListValid]
  | cons v vs ih =>
    rw [unitFiberRun,unitFiberUpdate,unit_fiber_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      apply interval_normalize_valid
      intro p hp
      simp only [List.mem_append,shiftFieldIntervals,List.mem_map] at hp
      rcases hp with (m | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
      · exact (ih q).1 p m
      · have h := (ih (q-v.1)).1 a ha
        omega
      · have h := (ih (q+v.1)).1 a ha
        omega
    · simp [mem,intervalListValid]

theorem unit_fiber_table_row_lookup (keys : List Int) (f : Int→List FieldInterval)
    {row : Int×List FieldInterval} (mem : row∈unitFiberTable keys f) :
    unitFiberLookup (unitFiberTable keys f) row.1=row.2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  rw [unit_fiber_lookup_table,ite_eq_left hq]

theorem unit_fiber_run_row_lookup (keys : List Int) (vs : List JointPoint)
    {row : Int×List FieldInterval} (mem : row∈unitFiberRun keys vs) :
    unitFiberLookup (unitFiberRun keys vs) row.1=row.2 := by
  cases vs <;> exact unit_fiber_table_row_lookup _ _ mem

theorem unit_fiber_run_keys (keys : List Int) (vs : List JointPoint) :
    (unitFiberRun keys vs).map Prod.fst=keys := by
  cases vs <;> simp [unitFiberRun,unitFiberStart,unitFiberUpdate,unitFiberTable,List.map_map,Function.comp_def]

theorem unit_fiber_points_in_row {keys : List Int} {vs : List JointPoint} {row : Int×List FieldInterval}
    (mem : row∈unitFiberRun keys vs) (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) :
    ∀ x,unitIntervalUnion row.2 x↔pointScore vs row.1 x := by
  intro x
  rw [← unit_fiber_run_row_lookup keys vs mem]
  exact unit_fiber_run_exact keys vs cover row.1 x

theorem unit_fiber_endpoint_bound {keys : List Int} {vs : List JointPoint} {row : Int×List FieldInterval}
    (mem : row∈unitFiberRun keys vs) (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    {p : FieldInterval} (hp : p∈row.2) :
    p.1.natAbs≤jointRadius vs+1 ∧ p.2.natAbs≤jointRadius vs+1 := by
  have width := unit_fiber_run_valid keys vs row.1
  rw [unit_fiber_run_row_lookup keys vs mem] at width
  have w := width.1 p hp
  have a := (unit_fiber_points_in_row mem cover p.1).mp ⟨p,hp,le_rfl,by omega⟩
  have b := (unit_fiber_points_in_row mem cover (p.2-1)).mp ⟨p,hp,by omega,by omega⟩
  have lo := (joint_point_radius vs a).2
  have hi := (joint_point_radius vs b).2
  omega

#print axioms unit_interval_normalize
#print axioms unit_fiber_run_exact
#print axioms unit_fiber_run_valid
#print axioms unit_fiber_endpoint_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


