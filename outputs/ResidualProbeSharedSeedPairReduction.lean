import ResidualProbeSharedSeedSearchCoverage

/-! Whitelist filtering and forced choices give an exact factorization of the seed budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)

abbrev Input := Groups × List Nat
abbrev Edges := List (Nat × Nat)

def restrictGroup (allowed group : List Nat) : List Nat := (group.filter allowed.contains).dedup

def normalized (q : Input) : Groups := q.1.map (restrictGroup q.2)

def singles (rows : Groups) : List Nat := (rows.filter fun g => g.length == 1).flatten.dedup

def residual (rows : Groups) (force : List Nat) : Groups :=
  rows.filter (fun g => !(g.any force.contains))

def pairOnly (rows : Groups) : Bool := rows.all (fun g => g.length == 2)

def edges (rows : Groups) : Edges := rows.map (fun g => (g.getD 0 0,g.getD 1 0))

def edgeCover (es : Edges) (s : Finset Nat) : Prop := ∀ e ∈ es,e.1 ∈ s ∨ e.2 ∈ s

def optimum (q : Input) (cost : Nat) : Prop :=
  (∃ s : Finset Nat,s ⊆ q.2.toFinset ∧ hits q.1 s ∧ s.card = cost) ∧
  ∀ s : Finset Nat,s ⊆ q.2.toFinset → hits q.1 s → cost ≤ s.card

theorem restrict_group_iff {allowed group : List Nat} {v : Nat} :
    v ∈ restrictGroup allowed group ↔ v ∈ group ∧ v ∈ allowed := by
  simp [restrictGroup,List.mem_filter]

theorem normalized_exact {q : Input} {s : Finset Nat} (legal : s ⊆ q.2.toFinset) :
    hits (normalized q) s ↔ hits q.1 s := by
  constructor
  · intro trimmed g used
    obtain ⟨v,hv,hs⟩ := trimmed _ (List.mem_map_of_mem used)
    exact ⟨v,(restrict_group_iff.mp hv).1,hs⟩
  · intro full g used
    obtain ⟨source,there,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,hv,hs⟩ := full _ there
    exact ⟨v,restrict_group_iff.mpr ⟨hv,List.mem_toFinset.mp (legal hs)⟩,hs⟩

theorem normalized_allowed {q : Input} {g : List Nat} {v : Nat} (row : g ∈ normalized q) (used : v ∈ g) :
    v ∈ q.2 := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp row
  exact (restrict_group_iff.mp used).2

theorem singles_iff {rows : Groups} {v : Nat} : v ∈ singles rows ↔ [v] ∈ rows := by
  simp only [singles,List.mem_dedup,List.mem_flatten,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨g,⟨row,count⟩,used⟩
    obtain ⟨x,equal⟩ := List.length_eq_one_iff.mp count
    subst g
    exact (List.mem_singleton.mp used) ▸ row
  · intro row
    exact ⟨[v],⟨row,rfl⟩,by simp⟩

theorem forced_subset {rows : Groups} {s : Finset Nat} (found : hits rows s) : (singles rows).toFinset ⊆ s := by
  intro v hv
  obtain ⟨u,member,picked⟩ := found _ (singles_iff.mp (List.mem_toFinset.mp hv))
  exact (List.mem_singleton.mp member) ▸ picked

theorem singles_allowed (q : Input) : (singles (normalized q)).toFinset ⊆ q.2.toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr (normalized_allowed (singles_iff.mp (List.mem_toFinset.mp hv)) (by simp))

theorem residual_iff {rows : Groups} {force g : List Nat} :
    g ∈ residual rows force ↔ g ∈ rows ∧ ∀ v ∈ g,v ∉ force := by
  simp only [residual,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,List.contains_iff_mem,
    not_exists,not_and]

theorem no_empty_hit {rows : Groups} {s : Finset Nat} (empty : [] ∈ rows) : ¬ hits rows s := by
  intro full
  obtain ⟨_,absent,_⟩ := full [] empty
  exact List.not_mem_nil absent

theorem split_exact {rows : Groups} {s : Finset Nat} :
    hits rows s ↔ (singles rows).toFinset ⊆ s ∧ hits (residual rows (singles rows)) (s \ (singles rows).toFinset) := by
  constructor
  · intro full
    refine ⟨forced_subset full,?_⟩
    intro g used
    obtain ⟨seen,notForced⟩ := residual_iff.mp used
    obtain ⟨v,hv,inS⟩ := full g seen
    exact ⟨v,hv,Finset.mem_sdiff.mpr ⟨inS,fun h => notForced v hv (List.mem_toFinset.mp h)⟩⟩
  · rintro ⟨fixed,rest⟩ g used
    classical
    by_cases met : ∃ v ∈ g,v ∈ singles rows
    · obtain ⟨v,hv,forced⟩ := met
      exact ⟨v,hv,fixed (List.mem_toFinset.mpr forced)⟩
    · obtain ⟨v,hv,inS⟩ := rest g (residual_iff.mpr ⟨used,fun v hv force => met ⟨v,hv,force⟩⟩)
      exact ⟨v,hv,(Finset.mem_sdiff.mp inS).1⟩

theorem pair_only_iff {rows : Groups} : pairOnly rows = true ↔ ∀ g ∈ rows,g.length = 2 := by
  simp [pairOnly,List.all_eq_true]

private theorem pair_shape {g : List Nat} (two : g.length = 2) : g = [g.getD 0 0,g.getD 1 0] := by
  rcases g with _ | ⟨u,_ | ⟨v,rest⟩⟩ <;> simp_all [List.getD]

theorem pairs_exact {rows : Groups} {s : Finset Nat} (shape : pairOnly rows = true) :
    edgeCover (edges rows) s ↔ hits rows s := by
  constructor
  · intro cover g used
    have pair := pair_shape (pair_only_iff.mp shape _ used)
    have hit := cover _ (List.mem_map_of_mem used)
    rcases hit with a | b
    · have found : g.getD 0 0 ∈ [g.getD 0 0,g.getD 1 0] := by simp
      exact ⟨g.getD 0 0,pair.symm ▸ found,a⟩
    · have found : g.getD 1 0 ∈ [g.getD 0 0,g.getD 1 0] := by simp
      exact ⟨g.getD 1 0,pair.symm ▸ found,b⟩
  · intro full e used
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,inside,selected⟩ := full _ hg
    have pair := pair_shape (pair_only_iff.mp shape _ hg)
    have endpoint : v = g.getD 0 0 ∨ v = g.getD 1 0 := by
      rw [pair] at inside
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using inside
    rcases endpoint with h | h
    · exact .inl (h ▸ selected)
    · exact .inr (h ▸ selected)

def vertices (es : Edges) : List Nat := (es.flatMap (fun e => [e.1,e.2])).dedup

theorem vertices_iff {es : Edges} {v : Nat} : v ∈ vertices es ↔ ∃ e ∈ es,v = e.1 ∨ v = e.2 := by
  simp [vertices,List.mem_flatMap]

theorem residual_vertices {q : Input} (shape : pairOnly (residual (normalized q) (singles (normalized q))) = true)
    {v : Nat} (present : v ∈ vertices (edges (residual (normalized q) (singles (normalized q))))) :
    v ∈ q.2 ∧ v ∉ singles (normalized q) := by
  obtain ⟨_,edge,endpoint⟩ := vertices_iff.mp present
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp edge
  have pair := pair_shape (pair_only_iff.mp shape _ hg)
  have member : v ∈ g := by
    rw [pair]
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using endpoint
  obtain ⟨seen,absent⟩ := residual_iff.mp hg
  exact ⟨normalized_allowed seen member,absent v member⟩

theorem optimum_grouped {q : Input} {cost budget : Nat} (best : optimum q cost) :
    grouped q.1 q.2 budget ∈ SmallRefutation ↔ cost ≤ budget := by
  rw [grouped_iff]
  constructor
  · rintro ⟨s,allowed,size,exactly⟩
    exact (best.2 s (fun _ h => List.mem_toFinset.mpr (allowed _ h)) exactly).trans size
  · intro le
    obtain ⟨s,allowed,fit,rfl⟩ := best.1
    exact ⟨s,fun _ h => List.mem_toFinset.mp (allowed h),le,fit⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
