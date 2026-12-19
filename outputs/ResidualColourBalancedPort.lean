import ResidualColourPortPhaseJoinCoverage

/-! Use both phases only on a small component of a two-vertex cut. -/
namespace CanonicalResidual.ColourApexFold.BalancedPort

open TwoPortProjection (Enclosed interior exterior rewrite)
open TwoPortProjection.Discovery (Cut Region frame component mem_available mem_component)
open TilePartialScan (parts)

def Valid (g : Graph) (cut : Region) : Prop :=
  Enclosed g cut.1 cut.2 ∧ cut.2.Nodup ∧ cut.2 ≠ [] ∧ 2*cut.2.length ≤ g.1.length-2

def offer (p : Cut × List Nat) : Option Region :=
  if 2*p.2.length ≤ p.1.1.1.length-2 then some (p.1.2,p.2) else none

def fromParts (p : Cut × List (List Nat)) : Option Region :=
  p.2.findSome? fun r => offer (p.1,r)

def atPair (q : Cut) : Option Region := fromParts (q,parts (frame q))

def locate (g : Graph) : Option Region := (TileScan.orderedCuts g).findSome? (atPair ∘ (g,·))

private theorem listed_ports {g : Graph} {e : Edge} (used : e ∈ TileScan.orderedCuts g) :
    e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 ≠ e.2 := by
  rcases List.mem_append.mp used with front | back
  · obtain ⟨x,y,lt⟩ := TwoPortProjection.Discovery.mem_pairs.mp front
    exact ⟨x,y,lt.ne⟩
  · obtain ⟨old,listed,rfl⟩ := List.mem_map.mp back
    obtain ⟨x,y,lt⟩ := TwoPortProjection.Discovery.mem_pairs.mp listed
    exact ⟨y,x,lt.ne.symm⟩

theorem listed_nodup {q : Cut} {r : List Nat} (used : r ∈ parts (frame q)) : r.Nodup := by
  obtain ⟨seed,_,rfl⟩ := PortPhaseForce.listed_component used
  exact (((List.nodup_dedup q.1.1).filter _).filter _)

theorem at_pair_valid {g : Graph} {e : Edge} {cut : Region} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) (hit : atPair (g,e) = some cut) : Valid g cut := by
  obtain ⟨r,used,offered⟩ := List.exists_of_findSome?_eq_some hit
  change offer ((g,e),r) = some cut at offered
  unfold offer at offered
  split at offered
  · rename_i budget
    have equal : (e,r) = cut := Option.some.inj offered
    subst cut
    have nodup := listed_nodup used
    obtain ⟨seed,starts,rfl⟩ := PortPhaseForce.listed_component used
    exact ⟨TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := seed) first last apart,
      nodup,List.ne_nil_of_mem (mem_component.mpr ⟨starts,.refl⟩),budget⟩
  · contradiction

theorem locate_valid {g : Graph} {cut : Region} (hit : locate g = some cut) : Valid g cut := by
  obtain ⟨e,used,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨first,last,apart⟩ := listed_ports used
  exact at_pair_valid first last apart found

theorem locate_complete {g : Graph} {e : Edge} {r : List Nat}
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2)
    (used : r ∈ parts (frame (g,e))) (size : 2*r.length ≤ g.1.length-2) : locate g ≠ none := by
  intro absent
  have skip := List.findSome?_eq_none_iff.mp absent e (TileScan.orderedCuts_complete first last apart)
  have denied : offer ((g,e),r) = none := List.findSome?_eq_none_iff.mp skip r used
  simp [offer,size] at denied

private theorem available_size {q : Cut} (first : q.2.1 ∈ q.1.1) (last : q.2.2 ∈ q.1.1)
    (apart : q.2.1 ≠ q.2.2) : (frame q).1.length ≤ q.1.1.length-2 := by
  have kept : (frame q).1 ⊆ q.1.1 := fun _ used => (mem_available.mp used).1
  have nodup : (frame q).1.Nodup := (List.nodup_dedup _).filter _
  have keepOut : ∀ v ∈ (frame q).1,v ≠ q.2.1 ∧ v ≠ q.2.2 :=
    fun _ used => (mem_available.mp used).2
  have combo : (q.2.1::q.2.2::(frame q).1).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => (keepOut _ h).2 rfl,nodup⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨apart,fun used => (keepOut _ used).1 rfl⟩
  have sub : (q.2.1::q.2.2::(frame q).1) ⊆ q.1.1 := by
    intro v used
    rcases List.mem_cons.mp used with rfl | used
    · exact first
    rcases List.mem_cons.mp used with rfl | used
    · exact last
    · exact kept used
  have h := combo.length_le_of_subset sub
  simp only [List.length_cons] at h
  omega

private theorem intersecting_parts {q : Cut} {a b : List Nat} {v : Nat}
    (first : a ∈ parts (frame q)) (last : b ∈ parts (frame q)) (left : v ∈ a) (right : v ∈ b) :
    a = b := by
  open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit in
  obtain ⟨s,_,rfl⟩ := PortPhaseForce.listed_component first
  obtain ⟨t,_,rfl⟩ := PortPhaseForce.listed_component last
  exact (TerminalCut.Ports.flood_same (mem_component.mp left).2).trans
    (TerminalCut.Ports.flood_same (mem_component.mp right).2).symm

theorem locate_of_two_parts {g : Graph} {e : Edge} {a b : List Nat}
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2)
    (left : a ∈ parts (frame (g,e))) (right : b ∈ parts (frame (g,e))) (different : a ≠ b) :
    locate g ≠ none := by
  let q : Cut := (g,e)
  have aSub : a ⊆ (frame q).1 := by
    obtain ⟨s,_,rfl⟩ := PortPhaseForce.listed_component left
    exact fun _ hv => (mem_component.mp hv).1
  have bSub : b ⊆ (frame q).1 := by
    obtain ⟨s,_,rfl⟩ := PortPhaseForce.listed_component right
    exact fun _ hv => (mem_component.mp hv).1
  have unique : (a ++ b).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨listed_nodup left,listed_nodup right,fun _ x _ y same => different (intersecting_parts left right x (same ▸ y))⟩
  have combined : (a ++ b).length ≤ (frame q).1.length :=
    unique.length_le_of_subset (fun _ hv => (List.mem_append.mp hv).elim (fun h => aSub h) (fun h => bSub h))
  have size : (a ++ b).length ≤ g.1.length-2 := combined.trans (available_size (q := q) first last apart)
  simp only [List.length_append] at size
  by_cases shorter : a.length ≤ b.length
  · exact locate_complete first last apart left (by omega)
  · exact locate_complete first last apart right (by omega)

def regionGraph (g : Graph) (cut : Region) (same : Bool) : Graph :=
  PairQuotient.normalize (PortPhaseForce.materialize ((interior g cut.1 cut.2,cut.1),same))

theorem region_graph_exact {g : Graph} {cut : Region} (valid : Valid g cut) (same : Bool) :
    Colourable (regionGraph g cut same) 3 ↔ TwoPortProjection.Phase g cut.1 cut.2 same := by
  exact (PairQuotient.normalize_exact _ 3).trans
    ((PortPhaseForce.materialize_exact (OnePortPeel.induced_scope _ _)
      (TwoPortProjection.interior_member.mpr (.inl rfl))
      (TwoPortProjection.interior_member.mpr (.inr (.inl rfl))) valid.1.distinct same).trans
      (PortPhaseForce.realizes_phase g cut.1 cut.2 same))

theorem region_graph_size {g : Graph} {cut : Region} (same : Bool) :
    (regionGraph g cut same).1.length ≤ cut.2.length+2 := by
  cases same
  · exact Nat.le_refl _
  · exact List.length_filter_le _ _

theorem exterior_size {g : Graph} {cut : Region} (valid : Valid g cut) :
    (exterior g cut.2).1.length ≤ g.1.length-cut.2.length := by
  let r := cut.2
  have included : r ⊆ g.1.filter r.contains := fun v used =>
    List.mem_filter.mpr ⟨valid.1.contained used,List.contains_iff_mem.mpr used⟩
  have count : r.length ≤ (g.1.filter r.contains).length := valid.2.1.length_le_of_subset included
  have size : g.1.length = (g.1.filter r.contains).length + (g.1.filter (fun v => !r.contains v)).length := by
    simpa [List.countP_eq_length_filter] using List.length_eq_countP_add_countP r.contains (l := g.1)
  change (g.1.filter (fun v => !r.contains v)).length ≤ g.1.length-r.length
  omega

theorem rewrite_size {g : Graph} {cut : Region} {same diff : Bool} {next : Graph}
    (valid : Valid g cut) (found : rewrite g cut.1 cut.2 same diff = some next) :
    next.1.length ≤ g.1.length-cut.2.length := by
  have outside := exterior_size valid
  cases same <;> cases diff <;> simp [rewrite] at found
  · subst next
    exact outside
  · subst next
    exact (List.length_filter_le _ _).trans outside
  · subst next
    exact outside

def weight (n : Nat) : Nat := max 1 (n-2)

def budget (n : Nat) : Nat := weight n * weight n

theorem phase_smaller {g : Graph} {cut : Region} (valid : Valid g cut) (same : Bool) :
    (regionGraph g cut same).1.length < g.1.length := by
  have s : 0 < cut.2.length := List.length_pos_iff.mpr valid.2.2.1
  have balance := valid.2.2.2
  have child := region_graph_size (g := g) (cut := cut) same
  omega

theorem remainder_smaller {g : Graph} {cut : Region} {same diff : Bool} {next : Graph}
    (valid : Valid g cut) (found : rewrite g cut.1 cut.2 same diff = some next) :
    next.1.length < g.1.length := by
  have s : 0 < cut.2.length := List.length_pos_iff.mpr valid.2.2.1
  have balance := valid.2.2.2
  have child := rewrite_size valid found
  omega

theorem half_square {n s : Nat} (pos : 0 < s) (small : 2*s ≤ n-2) :
    1 + s*s + s*s + (n-2-s)*(n-2-s) ≤ budget n := by
  let t := n-2-s
  have big : s ≤ t := by omega
  have tpos : 0 < t := by omega
  have cap : weight n = s+t := by unfold weight t; omega
  have extra : 1 ≤ s*t := Nat.succ_le_of_lt (Nat.mul_pos pos tpos)
  have duplicate := Nat.mul_le_mul_left s big
  change 1+s*s+s*s+t*t ≤ weight n*weight n
  rw [cap]
  nlinarith

theorem phase_budget {g : Graph} {cut : Region} (valid : Valid g cut) (same : Bool) :
    budget (regionGraph g cut same).1.length ≤ cut.2.length*cut.2.length := by
  have bound := region_graph_size (g := g) (cut := cut) same
  have pos : 0 < cut.2.length := List.length_pos_iff.mpr valid.2.2.1
  have size : weight (regionGraph g cut same).1.length ≤ cut.2.length := by unfold weight; omega
  exact Nat.mul_le_mul size size

theorem remainder_budget {g : Graph} {cut : Region} {same diff : Bool} {next : Graph}
    (valid : Valid g cut) (found : rewrite g cut.1 cut.2 same diff = some next) :
    budget next.1.length ≤ (g.1.length-2-cut.2.length)*(g.1.length-2-cut.2.length) := by
  have s : 0 < cut.2.length := List.length_pos_iff.mpr valid.2.2.1
  have balance := valid.2.2.2
  have bound := rewrite_size valid found
  have size : weight next.1.length ≤ g.1.length-2-cut.2.length := by unfold weight; omega
  exact Nat.mul_le_mul size size

end CanonicalResidual.ColourApexFold.BalancedPort
