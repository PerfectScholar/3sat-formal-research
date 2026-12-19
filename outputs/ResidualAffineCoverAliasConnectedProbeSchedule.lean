import ResidualAffineCoverAliasConnectedProbe
import ResidualScopeGuardStarTriangleFreeRecognition

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe

open Cslib Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck shapeCheck_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 1450000

abbrev Names := List Nat
abbrev Rows := List Names
abbrev Triple := Nat × Nat × Nat
abbrev SignedTriple := Literal Nat × Literal Nat × Literal Nat
abbrev SignedQuery := CNF Nat × SignedTriple
abbrev RowPath := Names × Nat × Names × Names
abbrev Paths := Rows × Nat × Names × Names
abbrev Context := Rows × Triple × Names × Names × Names
abbrev Prepared := CNF Nat × Rows × Bool
abbrev BatchInput := CNF Nat × List SignedTriple

def deck (f : CNF Nat) : Rows := f.map (List.map Prod.fst)

def neighbors (q : Rows × Nat) : Names := (q.1.filter fun r => r.contains q.2).flatten

def rowPath (q : RowPath) : Bool :=
  q.1.contains q.2.1 && q.1.any fun x =>
    q.2.2.1.contains x && q.1.any (fun y => x != y && q.2.2.2.contains y)

def paths (q : Paths) : Bool := q.1.any fun r => rowPath (r,q.2)

def contextOfRows (q : Rows × Triple) : Context :=
  (q.1,q.2,neighbors (q.1,q.2.1),neighbors (q.1,q.2.2.1),neighbors (q.1,q.2.2.2))

def context (q : CNF Nat × Triple) : Context := contextOfRows (deck q.1,q.2)

def fromContext (q : Context) : Bool :=
  let (rows,(u,v,w),nu,nv,nw) := q
  paths (rows,u,nv,nw) || (paths (rows,v,nu,nw) || paths (rows,w,nu,nv))

def separated (q : Context) : Bool :=
  let (_,(_,v,w),nu,nv,_) := q
  !(nu.contains v || (nu.contains w || nv.contains w))

def tagNames (t : SignedTriple) : Triple := (t.1.1,t.2.1.1,t.2.2.1)

def project (q : SignedQuery) : CNF Nat × Triple := (q.1,tagNames q.2)

def pinsOf (q : SignedQuery) : Clause Nat := [q.2.1,q.2.2.1,q.2.2.2]

def query (q : SignedQuery) : Query := (q.1,pinsOf q)

def stop (q : SignedQuery) : Bool :=
  let c := context (project q)
  (!fromContext c && separated c) && shapeCheck q.1

def screened (q : SignedQuery) : Bool := if stop q then false else trial (query q)

private theorem mapped_support {r : Clause Nat} {v : Nat} :
    v ∈ r.map Prod.fst ↔ v ∈ support r := List.mem_toFinset.symm

theorem neighbors_exact (f : CNF Nat) (u v : Nat) :
    v ∈ neighbors (deck f,u) ↔ CoOccurs f u v := by
  rw [neighbors,List.mem_flatten,CoOccurs]
  constructor
  · rintro ⟨r,usable,there⟩
    obtain ⟨source,check⟩ := List.mem_filter.mp usable
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp source
    exact ⟨s,hs,mapped_support.mp (List.contains_iff_mem.mp check),mapped_support.mp there⟩
  · rintro ⟨s,hs,left,right⟩
    exact ⟨s.map Prod.fst,List.mem_filter.mpr
      ⟨List.mem_map_of_mem hs,List.contains_iff_mem.mpr (mapped_support.mpr left)⟩,mapped_support.mpr right⟩

theorem paths_exact (f : CNF Nat) (p q w : Nat) :
    paths (deck f,p,neighbors (deck f,q),neighbors (deck f,w)) = true ↔ PathThrough f p q w := by
  simp only [paths,rowPath,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,
    neighbors_exact,PathThrough]
  constructor
  · rintro ⟨r,present,center,x,hx,left,y,hy,different,right⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp present
    exact ⟨s,hs,mapped_support.mp center,x,mapped_support.mp hx,y,mapped_support.mp hy,different,left,right⟩
  · rintro ⟨s,hs,center,x,hx,y,hy,different,left,right⟩
    exact ⟨s.map Prod.fst,List.mem_map_of_mem hs,mapped_support.mpr center,x,mapped_support.mpr hx,left,
      y,mapped_support.mpr hy,different,right⟩

theorem context_exact (f : CNF Nat) (u v w : Nat) :
    fromContext (context (f,u,v,w)) = true ↔ PathThrough f u v w ∨ PathThrough f v u w ∨ PathThrough f w u v := by
  simp only [context,contextOfRows,fromContext,Bool.or_eq_true,paths_exact]

theorem context_keeps_wedge {f : CNF Nat} {u v w : Nat} (connected : Wedge f {u,v,w}) :
    fromContext (context (f,u,v,w)) = true := by
  obtain ⟨p,hp,q,hq,s,hs,pq,qs,sp,path⟩ := connected
  have swapped := path_swap path
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq hs
  apply (context_exact f u v w).mpr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    first
    | contradiction
    | exact Or.inl path
    | exact Or.inl swapped
    | exact Or.inr (Or.inl path)
    | exact Or.inr (Or.inl swapped)
    | exact Or.inr (Or.inr path)
    | exact Or.inr (Or.inr swapped)

private theorem by_separation {f : CNF Nat} {u v w : Nat} {a b c : Bool}
    (spaced : separated (context (f,u,v,w)) = true) : OffRow f [(u,a),(v,b),(w,c)] := by
  let nu := neighbors (deck f,u)
  let nv := neighbors (deck f,v)
  have spec : (nu.contains v || (nu.contains w || nv.contains w)) = true ↔
      CoOccurs f u v ∨ CoOccurs f u w ∨ CoOccurs f v w := by
    simp only [nu,nv,Bool.or_eq_true,List.contains_iff_mem,neighbors_exact]
  have absent : (nu.contains v || (nu.contains w || nv.contains w)) ≠ true :=
    by simpa only [separated,context,contextOfRows,Bool.not_eq_true',Bool.eq_false_iff] using spaced
  have none : ¬ CoOccurs f u v ∧ ¬ CoOccurs f u w ∧ ¬ CoOccurs f v w := by
    have no := (not_congr spec).mp absent
    exact ⟨fun uv => no (.inl uv),fun uw => no (.inr (.inl uw)),fun vw => no (.inr (.inr vw))⟩
  intro r hr
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xr,pinX⟩ := Finset.mem_inter.mp hx
  obtain ⟨yr,pinY⟩ := Finset.mem_inter.mp hy
  simp only [pinNames,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.mem_insert,Finset.notMem_empty,or_false] at pinX pinY
  rcases pinX with rfl | rfl | rfl <;> rcases pinY with rfl | rfl | rfl
  · rfl
  · exact (none.1 ⟨r,hr,xr,yr⟩).elim
  · exact (none.2.1 ⟨r,hr,xr,yr⟩).elim
  · exact (none.1 ⟨r,hr,yr,xr⟩).elim
  · rfl
  · exact (none.2.2 ⟨r,hr,xr,yr⟩).elim
  · exact (none.2.1 ⟨r,hr,yr,xr⟩).elim
  · exact (none.2.2 ⟨r,hr,yr,xr⟩).elim
  · rfl

theorem stop_sound {q : SignedQuery} (stopped : stop q = true) : trial (query q) = false := by
  rcases q with ⟨f,⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩
  obtain ⟨⟨noPath,spaced⟩,shape⟩ := by
    simpa only [stop,project,Bool.and_eq_true] using stopped
  have valid := ((shapeCheck_exact f).mp shape).1
  have outside : OffRow f [(u,a),(v,b),(w,c)] := by_separation spaced
  have quiet : ¬ Wedge f (pinNames [(u,a),(v,b),(w,c)]) := by
    intro witness
    have raw : Wedge f {u,v,w} := by simpa [pinNames] using witness
    exact Bool.false_ne_true ((congrArg Bool.not (context_keeps_wedge raw)).symm.trans noPath)
  exact trial_false_without_wedge valid.1 valid.2 outside quiet

theorem screened_eq (q : SignedQuery) : screened q = trial (query q) := by
  cases h : stop q with
  | false => simp [screened,h]
  | true => simp [screened,h,stop_sound h]

def prepare (f : CNF Nat) : Prepared := (f,deck f,shapeCheck f)

def preparedProbe (p : Prepared × SignedTriple) : Bool :=
  let c := contextOfRows (p.1.2.1,tagNames p.2)
  if (!fromContext c && separated c) && p.1.2.2 then false else trial (query (p.1.1,p.2))

def checkMany (p : BatchInput) : List Bool :=
  let ready := prepare p.1
  p.2.map fun t => preparedProbe (ready,t)

theorem checkMany_eq (p : BatchInput) :
    checkMany p = p.2.map (fun t => trial (query (p.1,t))) := by
  apply List.map_congr_left
  intro t _
  exact screened_eq (p.1,t)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe
