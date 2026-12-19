import ResidualAffineCoverAliasConnectedProbeNative
import ResidualScopeGuardAnchorSelectorNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector (triples triples_mem triples_length)

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

abbrev Pair := Nat × Nat
abbrev Index := List (Nat × Names)
abbrev Contacts := Triple × Names × Names

def indexWith (p : Rows × Names) : Index :=
  p.2.map fun x => (x,(neighbors (p.1,x)).dedup)

def index (f : CNF Nat) : Index := indexWith (deck f,f.distinctVars)

def around (p : Index × Nat) : Names :=
  ((p.1.find? fun entry => entry.1 == p.2).map Prod.snd).getD []

theorem around_exact {f : CNF Nat} {x : Nat} (present : x ∈ f.distinctVars) :
    around (index f,x) = (neighbors (deck f,x)).dedup := by
  unfold around
  cases found : (index f).find? (fun entry => entry.1 == x) with
  | none =>
    have existsEntry : (x,(neighbors (deck f,x)).dedup) ∈ index f := List.mem_map_of_mem present
    have misses := List.find?_eq_none.mp found _ existsEntry
    simp at misses
  | some row =>
    have sign := List.find?_some (p := fun entry : Nat × Names => entry.1 == x) found
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have same : v = x := beq_iff_eq.mp sign
    subst v
    rfl

theorem mem_around {f : CNF Nat} {x v : Nat} (present : x ∈ f.distinctVars) :
    v ∈ around (index f,x) ↔ CoOccurs f v x := by
  rw [around_exact present,List.mem_dedup,neighbors_exact]
  unfold CoOccurs
  exact exists_congr fun r => and_congr_right' and_comm

theorem occurs_names {f : CNF Nat} {r : Clause Nat} {x : Nat}
    (present : r ∈ f) (seen : x ∈ support r) : x ∈ f.distinctVars := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp seen
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,present,l.2,hl⟩)

def templates (f : CNF Nat) : List Triple := (deck f).flatMap triples

theorem templates_mem {f : CNF Nat} {s : Triple} :
    s ∈ templates f ↔ ∃ r ∈ f,s.1 ∈ support r ∧ s.2.1 ∈ support r ∧ s.2.2 ∈ support r := by
  unfold templates
  constructor
  · intro h
    obtain ⟨xs,listed,used⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
    exact ⟨r,hr,by simpa only [support,List.mem_toFinset] using triples_mem.mp used⟩
  · rintro ⟨r,hr,uses⟩
    exact List.mem_flatMap.mpr ⟨r.map Prod.fst,List.mem_map_of_mem hr,
      triples_mem.mpr (by simpa only [support,List.mem_toFinset] using uses)⟩

def orientations (t : Triple) : List Triple :=
  let (p,q,w) := t
  [(p,q,w),(q,p,w),(q,w,p)]

def join (a : Nat × Names × Names) : List Triple :=
  a.2.1.flatMap fun q => a.2.2.flatMap fun w => orientations (a.1,q,w)

def expand (p : Index × Triple) : List Triple :=
  if p.2.2.1 == p.2.2.2 then [] else
    join (p.2.1,around (p.1,p.2.2.1),around (p.1,p.2.2.2))

def pathMenu (f : CNF Nat) : List Triple :=
  let neighborsIndex := index f
  (templates f).flatMap fun t => expand (neighborsIndex,t)

private theorem join_mem {p : Nat} {xs ys : Names} {t : Triple} :
    t ∈ join (p,xs,ys) ↔ ∃ q ∈ xs,∃ w ∈ ys,t ∈ orientations (p,q,w) := by
  simp only [join,List.mem_flatMap]

private theorem pathMenu_witness {f : CNF Nat} {t : Triple} :
    t ∈ pathMenu f ↔ ∃ p q w,PathThrough f p q w ∧ t ∈ orientations (p,q,w) := by
  constructor
  · intro found
    obtain ⟨⟨p,x,y⟩,seed,hit⟩ := List.mem_flatMap.mp found
    obtain ⟨r,hr,tag,inX,inY⟩ := templates_mem.mp seed
    by_cases different : x = y
    · simp [expand,different] at hit
    · have offered : t ∈ join (p,around (index f,x),around (index f,y)) := by
        simpa [expand,different] using hit
      obtain ⟨q,left,w,right,place⟩ := join_mem.mp offered
      exact ⟨p,q,w,⟨r,hr,tag,x,inX,y,inY,different,(mem_around (occurs_names hr inX)).mp left,
        (mem_around (occurs_names hr inY)).mp right⟩,place⟩
  · rintro ⟨p,q,w,path,place⟩
    obtain ⟨r,hr,tag,x,inX,y,inY,different,left,right⟩ := path
    refine List.mem_flatMap.mpr ⟨(p,x,y),templates_mem.mpr ⟨r,hr,tag,inX,inY⟩,?_⟩
    have included := join_mem.mpr ⟨q,(mem_around (occurs_names hr inX)).mpr left,
      w,(mem_around (occurs_names hr inY)).mpr right,place⟩
    simpa [expand,different] using included

theorem pathMenu_exact {f : CNF Nat} {t : Triple} :
    t ∈ pathMenu f ↔ PathThrough f t.1 t.2.1 t.2.2 ∨
      PathThrough f t.2.1 t.1 t.2.2 ∨ PathThrough f t.2.2 t.1 t.2.1 := by
  constructor
  · intro hit
    obtain ⟨p,q,w,path,place⟩ := pathMenu_witness.mp hit
    simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at place
    rcases place with rfl | rfl | rfl
    · exact Or.inl path
    · exact Or.inr (Or.inl path)
    · exact Or.inr (Or.inr path)
  · obtain ⟨u,v,w⟩ := t
    rintro (path | path | path)
    · exact pathMenu_witness.mpr ⟨u,v,w,path,by simp [orientations]⟩
    · exact pathMenu_witness.mpr ⟨v,u,w,path,by simp [orientations]⟩
    · exact pathMenu_witness.mpr ⟨w,u,v,path,by simp [orientations]⟩

theorem pathMenu_names {f : CNF Nat} {t : Triple} (hit : t ∈ pathMenu f) :
    t.1 ∈ f.distinctVars ∧ t.2.1 ∈ f.distinctVars ∧ t.2.2 ∈ f.distinctVars := by
  obtain ⟨p,q,w,path,place⟩ := pathMenu_witness.mp hit
  obtain ⟨r,hr,tag,_,_,_,_,_,⟨s,hs,left,_⟩,⟨b,hb,right,_⟩⟩ := path
  have pIn := occurs_names hr tag
  have qIn := occurs_names hs left
  have wIn := occurs_names hb right
  simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at place
  rcases place with rfl | rfl | rfl
  · exact ⟨pIn,qIn,wIn⟩
  · exact ⟨qIn,pIn,wIn⟩
  · exact ⟨qIn,wIn,pIn⟩

def pairs (xs : Names) : List Pair := xs.flatMap fun u => xs.map fun v => (u,v)

theorem pairs_mem {xs : Names} {p : Pair} : p ∈ pairs xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs := by
  obtain ⟨u,v⟩ := p
  simp [pairs,List.mem_flatMap,List.mem_map,Prod.mk.injEq]

def sharedPairs (f : CNF Nat) : List Pair := (deck f).flatMap pairs

theorem sharedPairs_exact {f : CNF Nat} {p : Pair} :
    p ∈ sharedPairs f ↔ CoOccurs f p.1 p.2 := by
  constructor
  · intro hit
    obtain ⟨xs,place,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp place
    exact ⟨r,hr,by simpa only [support,List.mem_toFinset] using pairs_mem.mp used⟩
  · rintro ⟨r,hr,both⟩
    exact List.mem_flatMap.mpr ⟨r.map Prod.fst,List.mem_map_of_mem hr,
      pairs_mem.mpr (by simpa only [support,List.mem_toFinset] using both)⟩

def pairPlacements (t : Triple) : List Triple :=
  let (p,q,w) := t
  [(p,q,w),(p,w,q),(w,p,q)]

def pairOffers (p : Names × Pair) : List Triple :=
  p.1.flatMap fun w => pairPlacements (p.2.1,p.2.2,w)

def sharedMenu (f : CNF Nat) : List Triple :=
  (sharedPairs f).flatMap fun e => pairOffers (f.distinctVars,e)

private theorem sharedMenu_witness {f : CNF Nat} {t : Triple} :
    t ∈ sharedMenu f ↔ ∃ p q w,CoOccurs f p q ∧ w ∈ f.distinctVars ∧ t ∈ pairPlacements (p,q,w) := by
  constructor
  · intro hit
    obtain ⟨⟨p,q⟩,present,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨w,hw,place⟩ := List.mem_flatMap.mp used
    exact ⟨p,q,w,sharedPairs_exact.mp present,hw,place⟩
  · rintro ⟨p,q,w,pair,hw,place⟩
    exact List.mem_flatMap.mpr ⟨(p,q),sharedPairs_exact.mpr pair,List.mem_flatMap.mpr ⟨w,hw,place⟩⟩

theorem sharedMenu_from_names {f : CNF Nat} {u v w : Nat} (hu : u ∈ f.distinctVars)
    (hv : v ∈ f.distinctVars) (hw : w ∈ f.distinctVars)
    (shared : CoOccurs f u v ∨ CoOccurs f u w ∨ CoOccurs f v w) : (u,v,w) ∈ sharedMenu f := by
  apply sharedMenu_witness.mpr
  rcases shared with h | h | h
  · exact ⟨u,v,w,h,hw,by simp [pairPlacements]⟩
  · exact ⟨u,w,v,h,hv,by simp [pairPlacements]⟩
  · exact ⟨v,w,u,h,hu,by simp [pairPlacements]⟩

theorem sharedMenu_names {f : CNF Nat} {t : Triple} (hit : t ∈ sharedMenu f) :
    t.1 ∈ f.distinctVars ∧ t.2.1 ∈ f.distinctVars ∧ t.2.2 ∈ f.distinctVars := by
  obtain ⟨p,q,w,⟨r,hr,left,right⟩,wIn,place⟩ := sharedMenu_witness.mp hit
  have pIn := occurs_names hr left
  have qIn := occurs_names hr right
  simp only [pairPlacements,List.mem_cons,List.not_mem_nil,or_false] at place
  rcases place with rfl | rfl | rfl
  · exact ⟨pIn,qIn,wIn⟩
  · exact ⟨pIn,wIn,qIn⟩
  · exact ⟨wIn,pIn,qIn⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration
