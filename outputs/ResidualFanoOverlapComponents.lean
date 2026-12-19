import ResidualFanoOverlapProjection
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components

open Cslib.Logic.PL
open Projection (packet ports triangles)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 1200000

abbrev Graph := List (Nat × Nat)
abbrev Tag := Triple × Nat

def increasingSeed (q : Triple) : Bool := decide (q.1 < q.2.1) && decide (q.2.1 < q.2.2)

def finishSeed (q : SeedQuery) : List Site := (group q).filter fun s => decide (s.1.2.2 < s.2.1)

def collect (p : Index × List Nat) : List Site :=
  ((seeds p.2).filter increasingSeed).flatMap fun q => finishSeed (p.1,q)

def catalog (f : CNF Nat) : List Site :=
  let rs := GlobalCut.recover f
  collect (index rs,GlobalCut.vertexNames rs)

theorem catalog_checked {f : CNF Nat} {s : Site} (found : s ∈ catalog f) :
    valid (index (GlobalCut.recover f),s) = true := by
  obtain ⟨seed,_,hit⟩ := List.mem_flatMap.mp found
  exact (mem_group.mp (List.mem_filter.mp hit).1).2

theorem catalog_complete {f : CNF Nat} {s : Site}
    (ordered : increasingSeed s.1 = true) (last : s.1.2.2 < s.2.1)
    (validSite : valid (index (GlobalCut.recover f),s) = true) : s ∈ catalog f := by
  let rs := GlobalCut.recover f
  have hasTag (e : Entry) (part : e ∈ requirements s) : e ∈ index rs :=
    List.contains_iff_mem.mp (List.all_eq_true.mp validSite e part)
  have live {u v w : Nat} (supported : ((u,v),w) ∈ index rs) {x : Nat} (hx : x ∈ [u,v,w]) :
      x ∈ GlobalCut.vertexNames rs := by
    obtain ⟨r,hr,words⟩ := entry_names supported
    exact List.mem_dedup.mpr (List.mem_flatten.mpr
      ⟨r,hr,List.mem_toFinset.mp (words ▸ List.mem_toFinset.mpr hx)⟩)
  have tagAB := hasTag ((s.1.1,s.1.2.1),anchor s) (by simp [requirements])
  have tagAC := hasTag ((s.1.1,s.1.2.2),s.2.2.2.1) (by simp [requirements])
  have seeded : s.1 ∈ seeds (GlobalCut.vertexNames rs) :=
    List.mem_flatMap.mpr ⟨_,live tagAB (by simp),List.mem_flatMap.mpr
      ⟨_,live tagAB (by simp),List.mem_map.mpr ⟨_,live tagAC (by simp),Prod.eta _⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨s.1,List.mem_filter.mpr ⟨seeded,ordered⟩,
    List.mem_filter.mpr ⟨mem_group.mpr ⟨rfl,validSite⟩,decide_eq_true last⟩⟩

def overlapKeys (s : Site) : List Triple :=
  let (a,b,c) := s.1
  let d := s.2.1
  [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]

def tags (ss : List Site) : List Tag := ss.flatMap fun s => (overlapKeys s).map (·,anchor s)

def firstOwner (q : List Tag × Tag) : Nat := ((q.1.find? fun t => t.1 == q.2.1).getD q.2).2

def seedLinks (ts : List Tag) : Graph := ts.map fun t => (t.2,firstOwner (ts,t))

def portLinks (s : Site) : Graph := [(anchor s,s.2.2.2.1),(anchor s,s.2.2.2.2)]

def network (ss : List Site) : Graph := ((ss.flatMap portLinks) ++ seedLinks (tags ss)).dedup

private theorem key_pairs {s : Site} {t : Triple} {a : Nat → Bool}
    (model : (packet s).eval a = true) (shared : t ∈ overlapKeys s) :
    (a t.1 ≠ a (anchor s) ∨ a t.2.1 ≠ a (anchor s)) ∧
    (a t.1 ≠ a (anchor s) ∨ a t.2.2 ≠ a (anchor s)) ∧
    (a t.2.1 ≠ a (anchor s) ∨ a t.2.2 ≠ a (anchor s)) := by
  have holds := ((packet_pairs s a).mp model).2
  have ab := holds (anchor s,s.1.1,s.1.2.1) (by simp [triangles])
  have ac := holds (s.2.2.2.1,s.1.1,s.1.2.2) (by simp [triangles])
  have ad := holds (s.2.2.2.2,s.1.1,s.2.1) (by simp [triangles])
  have bc := holds (s.2.2.2.2,s.1.2.1,s.1.2.2) (by simp [triangles])
  have bd := holds (s.2.2.2.1,s.1.2.1,s.2.1) (by simp [triangles])
  have cd := holds (anchor s,s.1.2.2,s.2.1) (by simp [triangles])
  simp only [overlapKeys,List.mem_cons,List.not_mem_nil,or_false] at shared
  rcases shared with rfl | rfl | rfl | rfl
  · exact ⟨ab,ac,bc⟩
  · exact ⟨ab,ad,bd⟩
  · exact ⟨ac,ad,cd⟩
  · exact ⟨bc,bd,cd⟩

theorem same_key_equal {s t : Site} {key : Triple} {a : Nat → Bool}
    (left : key ∈ overlapKeys s) (right : key ∈ overlapKeys t)
    (leftModel : (packet s).eval a = true) (rightModel : (packet t).eval a = true) :
    a (anchor s) = a (anchor t) := by
  have count : ∀ x y z u v : Bool,
      ((x ≠ u ∨ y ≠ u) ∧ (x ≠ u ∨ z ≠ u) ∧ (y ≠ u ∨ z ≠ u)) →
      ((x ≠ v ∨ y ≠ v) ∧ (x ≠ v ∨ z ≠ v) ∧ (y ≠ v ∨ z ≠ v)) → u = v := by
    intro x y z u v
    cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> decide
  exact count _ _ _ _ _ (key_pairs leftModel left) (key_pairs rightModel right)

private theorem firstOwner_mem {ts : List Tag} {t : Tag} (used : t ∈ ts) :
    (t.1,firstOwner (ts,t)) ∈ ts := by
  cases found : ts.find? (fun e => e.1 == t.1) with
  | none => simpa [firstOwner,found] using used
  | some e =>
    have key := beq_iff_eq.mp (List.find?_some (p := fun p : Tag => p.1 == t.1) found)
    have occurs := List.mem_of_find?_eq_some found
    have agreement : (t.1,e.2) = e := Prod.ext key.symm rfl
    simpa [firstOwner,found,agreement] using occurs

private theorem tag_spec {ss : List Site} {tag : Tag} (used : tag ∈ tags ss) :
    ∃ s ∈ ss, tag.1 ∈ overlapKeys s ∧ tag.2 = anchor s := by
  obtain ⟨s,hs,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨key,hk,rfl⟩ := List.mem_map.mp rest
  exact ⟨s,hs,hk,rfl⟩

theorem edge_sound {ss : List Site} {a : Nat → Bool}
    (models : ∀ s ∈ ss,(packet s).eval a = true) {p : Nat × Nat} (used : p ∈ network ss) :
    a p.1 = a p.2 := by
  rcases List.mem_append.mp (List.mem_dedup.mp used) with ports | shared
  · obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp ports
    have pair := local_ports (models s hs)
    simp only [portLinks,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact pair.1
    · exact pair.2
  · obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp shared
    obtain ⟨s,hs,hk,one⟩ := tag_spec ht
    obtain ⟨t,ht',hk',two⟩ := tag_spec (firstOwner_mem ht)
    simpa only [one,show firstOwner (tags ss,tag) = anchor t from two] using
      same_key_equal hk hk' (models s hs) (models t ht')

private theorem anchor_in (s : Site) : anchor s ∈ ports s := by simp [ports]

theorem network_port {ss : List Site} {p : Nat × Nat} (used : p ∈ network ss) :
    p.1 ∈ portBank ss ∧ p.2 ∈ portBank ss := by
  rcases List.mem_append.mp (List.mem_dedup.mp used) with localEdges | shared
  · obtain ⟨s,hs,chosen⟩ := List.mem_flatMap.mp localEdges
    simp only [portLinks,List.mem_cons,List.not_mem_nil,or_false] at chosen
    rcases chosen with rfl | rfl <;> constructor <;> exact List.mem_flatMap.mpr ⟨s,hs,by simp [ports]⟩
  · obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp shared
    obtain ⟨s,hs,_,one⟩ := tag_spec ht
    obtain ⟨t,ht',_,two⟩ := tag_spec (firstOwner_mem ht)
    exact ⟨List.mem_flatMap.mpr ⟨s,hs,one.symm ▸ anchor_in s⟩,
      List.mem_flatMap.mpr ⟨t,ht',two.symm ▸ anchor_in t⟩⟩

private theorem key_incidence {ss : List Site} {s : Site} (used : s ∈ ss)
    {key : Triple} (on : key ∈ overlapKeys s) :
    (anchor s,firstOwner (tags ss,(key,anchor s))) ∈ network ss := by
  have tag : (key,anchor s) ∈ tags ss := List.mem_flatMap.mpr ⟨s,used,List.mem_map_of_mem on⟩
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem tag))

theorem shared_key_walk {ss : List Site} {s t : Site} (one : s ∈ ss) (two : t ∈ ss)
    {key : Triple} (hs : key ∈ overlapKeys s) (ht : key ∈ overlapKeys t) :
    Merge.Walk (network ss) (anchor s) (anchor t) := by
  have same : firstOwner (tags ss,(key,anchor s)) = firstOwner (tags ss,(key,anchor t)) := by
    have occurs : (key,anchor s) ∈ tags ss := List.mem_flatMap.mpr ⟨s,one,List.mem_map_of_mem hs⟩
    unfold firstOwner
    change ((List.find? (fun e : Tag => e.1 == key) (tags ss)).getD (key,anchor s)).2 = _
    cases h : (tags ss).find? (fun e : Tag => e.1 == key) with
    | none => exact ((List.find?_eq_none.mp h) _ occurs (by simp)).elim
    | some x => rfl
  have first : Merge.Walk (network ss) (anchor s) (firstOwner (tags ss,(key,anchor t))) := by
    rw [← same]
    exact .tail .refl (Or.inl (key_incidence one hs))
  exact first.tail (Or.inr (key_incidence two ht))

abbrev Located := Site × Nat

def locate (ss : List Site) : List Located :=
  let m := Batch.aliases (network ss)
  ss.map fun s => (s,Batch.lookup m (anchor s))

theorem located_iff {ss : List Site} {p : Located} :
    p ∈ locate ss ↔ p.1 ∈ ss ∧ p.2 = Batch.representative (network ss) (anchor p.1) := by
  constructor
  · intro used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    exact ⟨hs,rfl⟩
  · rintro ⟨yes,same⟩
    exact List.mem_map.mpr ⟨p.1,yes,Prod.ext rfl same.symm⟩

theorem located_port {ss : List Site} {p : Located} (used : p ∈ locate ss) : p.2 ∈ portBank ss := by
  obtain ⟨hs,root⟩ := located_iff.mp used
  rw [root]
  have walk := Batch.representative_walk (network ss) (anchor p.1)
  have stable {v : Nat} (path : Merge.Walk (network ss) (anchor p.1) v) : v ∈ portBank ss := by
    induction path with
    | refl => exact List.mem_flatMap.mpr ⟨p.1,hs,anchor_in p.1⟩
    | tail _ side _ => exact side.elim (fun edge => (network_port edge).2) (fun edge => (network_port edge).1)
  exact stable walk

theorem located_sound {ss : List Site} {p : Located} (used : p ∈ locate ss) {a : Nat → Bool}
    (models : ∀ s ∈ ss,(packet s).eval a = true) : a (anchor p.1) = a p.2 := by
  rw [(located_iff.mp used).2]
  apply Merge.walk_eq a _ (Batch.representative_walk _ _)
  intro x y move
  exact move.elim (edge_sound models) (fun edge => (edge_sound models edge).symm)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components
