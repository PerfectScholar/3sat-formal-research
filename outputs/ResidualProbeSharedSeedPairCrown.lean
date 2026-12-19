import ResidualProbeSharedSeedPairNeighborhoodNative

/-! A matching that saturates the neighborhood of an independent region pays for its removal. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff neighbors)

def incident (es : Edges) (side : List Nat) : Edges :=
  es.filter fun e => side.contains e.1 || side.contains e.2

def head (cross : Edges) (side : List Nat) : List Nat :=
  (vertices cross).filter fun v => !side.contains v

def independent (es : Edges) (side : List Nat) : Bool :=
  es.all fun e => !(side.contains e.1 && side.contains e.2)

theorem incident_iff {es : Edges} {side : List Nat} {e : Nat × Nat} :
    e ∈ incident es side ↔ e ∈ es ∧ (e.1 ∈ side ∨ e.2 ∈ side) := by
  simp [incident]

theorem head_iff {cross : Edges} {side : List Nat} {v : Nat} :
    v ∈ head cross side ↔ v ∈ vertices cross ∧ v ∉ side := by
  simp [head]

theorem independent_exact {es : Edges} {side : List Nat} :
    independent es side = true ↔ ∀ e ∈ es,¬(e.1 ∈ side ∧ e.2 ∈ side) := by
  simp [independent,List.all_eq_true,Bool.eq_false_iff]
  constructor
  · exact fun h a b he ha => (h a b he).resolve_left (fun no => no ha)
  · intro h a b he
    by_cases ha : a ∈ side
    · exact Or.inr (h a b he ha)
    · exact Or.inl ha

private theorem head_in {es : Edges} {side : List Nat} :
    head (incident es side) side ⊆ vertices es := fun _ h =>
  Pivot.vertices_mono (fun _ edge => (incident_iff.mp edge).1) (head_iff.mp h).1

theorem incident_bipartite {es : Edges} {side : List Nat} (apart : independent es side = true) :
    Bipartite (incident es side) := by
  refine ⟨side.contains,?_⟩
  intro e he
  obtain ⟨original,left | right⟩ := incident_iff.mp he
  · have other : e.2 ∉ side := fun h => independent_exact.mp apart e original ⟨left,h⟩
    simp [left,other]
  · have other : e.1 ∉ side := fun h => independent_exact.mp apart e original ⟨h,right⟩
    simp [other,right]

theorem head_covers {es : Edges} {side : List Nat} (apart : independent es side = true) :
    edgeCover (incident es side) (head (incident es side) side).toFinset := by
  intro e he
  obtain ⟨old,left | right⟩ := incident_iff.mp he
  · exact Or.inr (List.mem_toFinset.mpr (head_iff.mpr ⟨vertices_iff.mpr ⟨e,he,Or.inr rfl⟩,
      fun other => independent_exact.mp apart e old ⟨left,other⟩⟩))
  · exact Or.inl (List.mem_toFinset.mpr (head_iff.mpr ⟨vertices_iff.mpr ⟨e,he,Or.inl rfl⟩,
      fun other => independent_exact.mp apart e old ⟨other,right⟩⟩))

theorem separate_regions {es : Edges} {side : List Nat} (apart : independent es side = true) :
    Disjoint (vertices (incident es side)).toFinset
      (vertices (drop es (head (incident es side) side))).toFinset := by
  refine Finset.disjoint_left.mpr fun v incidentName residualName => ?_
  let cross := incident es side
  let pins := head cross side
  have before : v ∈ vertices cross := List.mem_toFinset.mp incidentName
  obtain ⟨e,kept,endpoint⟩ := vertices_iff.mp (List.mem_toFinset.mp residualName)
  have remains : e ∈ es ∧ e.1 ∉ pins ∧ e.2 ∉ pins := drop_iff.mp kept
  have outside : v ∉ pins := endpoint.elim (fun eq => eq.symm ▸ remains.2.1) (fun eq => eq.symm ▸ remains.2.2)
  have belongs : v ∈ side := by
    by_contra miss
    exact outside (head_iff.mpr ⟨before,miss⟩)
  have inCross : e ∈ cross :=
    incident_iff.mpr ⟨remains.1,endpoint.elim (fun eq => Or.inl (eq ▸ belongs)) (fun eq => Or.inr (eq ▸ belongs))⟩
  have separate := independent_exact.mp apart e remains.1
  rcases endpoint with same | same
  · exact remains.2.2 (head_iff.mpr ⟨vertices_iff.mpr ⟨e,inCross,Or.inr rfl⟩,
      fun r => separate ⟨same ▸ belongs,r⟩⟩)
  · exact remains.2.1 (head_iff.mpr ⟨vertices_iff.mpr ⟨e,inCross,Or.inl rfl⟩,
      fun l => separate ⟨l,same ▸ belongs⟩⟩)

theorem undo {es : Edges} {side : List Nat} {n : Nat} (apart : independent es side = true)
    (matched : pairMinimum (incident es side) = some (head (incident es side) side).length)
    (remaining : Exact (drop es (head (incident es side) side)) n) :
    Exact es ((head (incident es side) side).length+n) := by
  let cross := incident es side
  let pins := head cross side
  let kept := drop es pins
  let names := (vertices cross).toFinset
  obtain ⟨⟨s,within,_,hit,count⟩,_⟩ := Pivot.force_exact ((List.nodup_dedup _).filter _) head_in remaining
  refine ⟨⟨s,within,hit,count⟩,fun t cover => ?_⟩
  have across : edgeCover cross (t ∩ names) := by
    intro e he
    exact (cover _ (incident_iff.mp he).1).imp
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩)⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩)⟩)
  have outside : edgeCover kept (t \ names) := by
    have separate := separate_regions apart
    intro e he
    exact (cover _ (drop_iff.mp he).1).imp
      (fun h => Finset.mem_sdiff.mpr ⟨h,fun bad => Finset.disjoint_left.mp separate bad
        (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩))⟩)
      (fun h => Finset.mem_sdiff.mpr ⟨h,fun bad => Finset.disjoint_left.mp separate bad
        (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩))⟩)
  have bound₁ := (pair_minimum_exact matched).2 _ across
  have bound₂ := remaining.2 _ outside
  have sum := Finset.card_sdiff_add_card_inter t names
  change pins.length ≤ (t ∩ names).card at bound₁
  change pins.length+n ≤ t.card
  omega

def profile (es : Edges) (side : List Nat) : Edges × List Nat :=
  let cross := incident es side
  (cross,head cross side)

def accept (es : Edges) (side : List Nat) : Option Packet :=
  let x := profile es side
  if x.2.isEmpty || decide (side.length < x.2.length) || !independent es side then none
  else if pairMinimum x.1 == some x.2.length then some (drop es x.2,x.2.length) else none

private theorem residual_names {es : Edges} {pins : List Nat} {v : Nat}
    (inside : v ∈ vertices (drop es pins)) : v ∈ vertices es ∧ v ∉ pins := by
  obtain ⟨e,he,endpoint⟩ := vertices_iff.mp inside
  obtain ⟨old,a,b⟩ := drop_iff.mp he
  exact ⟨vertices_iff.mpr ⟨e,old,endpoint⟩,endpoint.elim (fun eq => eq.symm ▸ a) (fun eq => eq.symm ▸ b)⟩

theorem accept_rule {es : Edges} {side : List Nat} {q : Packet} (outcome : accept es side = some q) :
    Joint.Rule es q := by
  unfold accept at outcome
  dsimp only [profile] at outcome
  split at outcome
  · simp at outcome
  rename_i gate
  have good : independent es side = true := by
    cases h : independent es side
    · simp [h] at gate
    · rfl
  have positive : 0 < (head (incident es side) side).length := by
    apply List.length_pos_iff.mpr
    intro empty
    simp [empty] at gate
  split at outcome
  · rename_i eq
    have pair : pairMinimum (incident es side) = some (head (incident es side) side).length :=
      beq_iff_eq.mp eq
    obtain rfl := Option.some.inj outcome
    let pins := head (incident es side) side
    refine ⟨List.length_filter_le _ _,fun _ h => (residual_names h).1,?_,positive,undo good pair⟩
    let left := (vertices (drop es pins)).toFinset
    let right := pins.toFinset
    have apart : Disjoint left right := Finset.disjoint_left.mpr
      (fun _ h j => (residual_names (List.mem_toFinset.mp h)).2 (List.mem_toFinset.mp j))
    have sub : left ∪ right ⊆ (vertices es).toFinset :=
      Finset.union_subset (fun _ h => List.mem_toFinset.mpr (residual_names (List.mem_toFinset.mp h)).1)
        (fun _ h => List.mem_toFinset.mpr (head_in (List.mem_toFinset.mp h)))
    have size := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint apart] at size
    have vcard (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have hcard : pins.toFinset.card = pins.length :=
      List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
    simpa only [left,right,vcard,hcard] using size
  · simp at outcome

theorem accept_names {es : Edges} {side : List Nat} {q : Packet} (outcome : accept es side = some q) :
    ∃ pinned : List Nat,q = (drop es pinned,pinned.length) := by
  unfold accept at outcome
  dsimp only at outcome
  split at outcome
  · simp at outcome
  · split at outcome
    · exact ⟨(profile es side).2,(Option.some.inj outcome).symm⟩
    · simp at outcome

def probe (es : Edges) (v : Nat) : Option Packet := accept es (neighbors es v)

def extra (es : Edges) : Option Packet := (vertices es).findSome? (probe es)

theorem extra_rule {es : Edges} {q : Packet} (answer : extra es = some q) : Joint.Rule es q := by
  obtain ⟨_,v,_,_,used,_⟩ := List.findSome?_eq_some_iff.mp answer
  exact accept_rule used

theorem extra_none (es : Edges) : extra es = none ↔ ∀ v ∈ vertices es,probe es v = none :=
  List.findSome?_eq_none_iff

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown
