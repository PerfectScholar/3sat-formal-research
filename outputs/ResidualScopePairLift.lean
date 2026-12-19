import ResidualScopeConsistency

/-! Cache the exact joint relation of two scopes before enforcing shared support. -/
namespace CanonicalResidual.ScopePairLift

open Cslib.Logic.PL
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word Names Reads Models)

def names (t u : Table) : Names := (t.1 ++ u.1).dedup

def mergedValue (t u : Table) (w z : Word) (v : Nat) : Bool :=
  if t.1.contains v then value t.1 w v else value u.1 z v

def mergeWord (t u : Table) (w z : Word) : Word := (names t u).map (mergedValue t u w z)

theorem value_mapped (ns : Names) (a : Nat → Bool) {v : Nat} (used : v ∈ ns) :
    value ns (ns.map a) v = a v := by
  simp only [value,List.getElem?_map,List.getElem?_idxOf used,Option.map_some,Option.getD_some]

theorem names_exact (t u : Table) (v : Nat) : v ∈ names t u ↔ v ∈ t.1 ∨ v ∈ u.1 := by
  simp [names]

def fuse (t u : Table) : Table :=
  (names t u,t.2.flatMap fun w =>
    (u.2.filter (ScopeConsistency.agrees t u w)).map (mergeWord t u w))

private theorem merge_reads (t u : Table) (w z : Word) (fits : ScopeConsistency.agrees t u w z = true) :
    (∀ v ∈ t.1, value (names t u) (mergeWord t u w z) v = value t.1 w v) ∧
    (∀ v ∈ u.1, value (names t u) (mergeWord t u w z) v = value u.1 z v) := by
  constructor
  · intro v present
    rw [mergeWord,value_mapped _ _ ((names_exact ..).mpr (Or.inl present))]
    simp [mergedValue,present]
  · intro v present
    rw [mergeWord,value_mapped _ _ ((names_exact ..).mpr (Or.inr present))]
    by_cases shared : v ∈ t.1
    · simpa [mergedValue,shared] using (ScopeConsistency.agrees_exact ..).mp fits v shared present
    · simp [mergedValue,shared]

theorem reads_fuse (t u : Table) (a : Nat → Bool) : Reads (fuse t u) a ↔ Reads t a ∧ Reads u a := by
  constructor
  · rintro ⟨q,used,read⟩
    obtain ⟨w,hw,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
    obtain ⟨source,fits⟩ := List.mem_filter.mp hz
    have both := merge_reads t u w z fits
    exact ⟨⟨w,hw,fun v hv => (both.1 v hv).symm.trans (read v ((names_exact ..).mpr (Or.inl hv)))⟩,
      ⟨z,source,fun v hv => (both.2 v hv).symm.trans (read v ((names_exact ..).mpr (Or.inr hv)))⟩⟩
  · rintro ⟨⟨w,hw,read⟩,⟨z,hz,other⟩⟩
    have fits := (ScopeConsistency.agrees_exact t u w z).mpr (fun v ht hu => (read v ht).trans (other v hu).symm)
    have both := merge_reads t u w z fits
    refine ⟨mergeWord t u w z,List.mem_flatMap.mpr ⟨w,hw,List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,fits⟩)⟩,?_⟩
    intro v seen
    rcases (names_exact ..).mp seen with here | there
    · exact (both.1 v here).trans (read v here)
    · exact (both.2 v there).trans (other v there)

def tailJoins (ts : Tables) (p : Table × Nat) : Tables := (ts.drop (p.2+1)).map (fuse p.1)

def lift (ts : Tables) : Tables := ts ++ ts.zipIdx.flatMap (tailJoins ts)

theorem join_occurs {ts : Tables} {i j : Nat} {t u : Table} (left : ts[i]? = some t)
    (right : ts[j]? = some u) (order : i < j) : fuse t u ∈ lift ts := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(t,i),List.mk_mem_zipIdx_iff_getElem?.mpr left,List.mem_map_of_mem ?_⟩
  have next : (ts.drop (i+1))[j-(i+1)]? = some u := by
    rw [List.getElem?_drop,show i+1+(j-(i+1)) = j by omega,right]
  exact List.mem_of_getElem? next

theorem lift_source {ts : Tables} {t : Table} (seen : t ∈ lift ts) :
    t ∈ ts ∨ ∃ u ∈ ts, ∃ v ∈ ts, t = fuse u v := by
  rcases List.mem_append.mp seen with old | added
  · exact Or.inl old
  · obtain ⟨⟨u,i⟩,hu,rest⟩ := List.mem_flatMap.mp added
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rest
    exact Or.inr ⟨u,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hu),v,List.mem_of_mem_drop hv,rfl⟩

theorem lift_models (ts : Tables) (a : Nat → Bool) : Models (lift ts) a ↔ Models ts a := by
  constructor
  · intro model t used
    exact model t (List.mem_append_left _ used)
  · intro model t used
    rcases lift_source used with direct | ⟨u,hu,v,hv,rfl⟩
    · exact model t direct
    · exact (reads_fuse ..).mpr ⟨model u hu,model v hv⟩

theorem fuse_width (t u : Table) : (fuse t u).1.length ≤ t.1.length + u.1.length := by
  simpa only [fuse,names,List.length_append] using (List.dedup_sublist (t.1 ++ u.1)).length_le

theorem fuse_count (t u : Table) : (fuse t u).2.length ≤ t.2.length * u.2.length := by
  have bound (ws : List Word) : (ws.flatMap fun w =>
      (u.2.filter (ScopeConsistency.agrees t u w)).map (mergeWord t u w)).length ≤ ws.length * u.2.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have count : (u.2.filter (ScopeConsistency.agrees t u w)).length ≤ u.2.length := List.filter_sublist.length_le
      omega
  exact bound t.2

theorem lift_count (ts : Tables) : (lift ts).length ≤ ts.length + ts.length * ts.length := by
  have count (ps : List (Table × Nat)) : (ps.flatMap (tailJoins ts)).length ≤ ps.length * ts.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have row : (tailJoins ts p).length ≤ ts.length := by simp [tailJoins]
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have proof := count ts.zipIdx
  simpa only [lift,List.length_append,List.length_zipIdx,Nat.add_le_add_iff_left] using
    Nat.add_le_add_left proof ts.length

theorem initial_bounds {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ t ∈ lift (ScopeConsistency.tables f), t.1.length ≤ 6 ∧ t.2.length ≤ 64 := by
  have original (t : Table) (used : t ∈ ScopeConsistency.tables f) : t.1.length ≤ 3 ∧ t.2.length ≤ 8 := by
    obtain ⟨e,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,hr,rfl⟩ := SameScopeTrim.entry_source listed
    refine ⟨?_,List.filter_sublist.length_le⟩
    simpa [SameScopeTrim.table,SameScopeTrim.scope] using width _ (SameScopeTrim.headOfScope_mem hr).1
  intro t used
  rcases lift_source used with direct | ⟨u,hu,v,hv,rfl⟩
  · obtain ⟨names,words⟩ := original t direct
    omega
  · obtain ⟨ul,uw⟩ := original u hu
    obtain ⟨vl,vw⟩ := original v hv
    exact ⟨(fuse_width ..).trans (by omega),(fuse_count ..).trans (Nat.mul_le_mul uw vw)⟩

def reject (ts : Tables) : Bool := ScopeConsistency.emptyTable (ScopeConsistency.close (lift ts))

theorem reject_sound {ts : Tables} (hit : reject ts = true) (a : Nat → Bool) : ¬ Models ts a := by
  intro model
  exact ScopeConsistency.empty_rejects hit a
    ((ScopeConsistency.models_close _ a).mpr ((lift_models _ a).mpr model))

end CanonicalResidual.ScopePairLift
