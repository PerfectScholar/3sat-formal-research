import AffineWitnessCoverLower

/-! An affine certificate contained in the AND graph projects to an affine witness domain. -/

namespace AffineRejectionGraph

open AffinePivotDefect (F₂)
open AffineUnionProjection AffineWitnessRegion AffineWitnessCoverLower

abbrev Ambient (n : Nat) := Point n × Output n

def Graph {n : Nat} (p : Ambient n) : Prop := p.2 = andOutput p.1

def Sound {n : Nat} (p : Flat (Ambient n)) : Prop :=
  ∀ x, p.Has x → Graph x

private def projectFirst {n : Nat} : Ambient n →ₗ[F₂] Point n := LinearMap.fst _ _ _
private def projectLast {n : Nat} : Ambient n →ₗ[F₂] Output n := LinearMap.snd _ _ _

private theorem shifted_point {n : Nat} (p : Flat (Ambient n)) (d : p.direction) :
    p.Has (p.center + d.val) := by
  change p.center + d.val - p.center ∈ p.direction
  simpa only [add_sub_cancel_left] using d.property

private def directionsForward {n : Nat} (p : Flat (Ambient n)) :
    p.direction →ₗ[F₂] (p.map projectFirst).direction where
  toFun d := ⟨d.val.1, Submodule.mem_map.mpr ⟨d.val, d.property, rfl⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem directions_bijective {n : Nat} (p : Flat (Ambient n)) (sound : Sound p) :
    Function.Bijective (directionsForward p) := by
  constructor
  · intro a b equal
    have first := congrArg (fun d : (p.map projectFirst).direction => d.val) equal
    change a.val.1 = b.val.1 at first
    have ha := sound (p.center + a.val) (shifted_point p a)
    have hb := sound (p.center + b.val) (shifted_point p b)
    change p.center.2 + a.val.2 = andOutput (p.center.1 + a.val.1) at ha
    change p.center.2 + b.val.2 = andOutput (p.center.1 + b.val.1) at hb
    rw [first, ← hb] at ha
    exact Subtype.ext (Prod.ext first (add_left_cancel ha))
  · intro d
    obtain ⟨z, original, maps⟩ := Submodule.mem_map.mp d.property
    exact ⟨⟨z, original⟩, Subtype.ext maps⟩

private noncomputable def projectDirections {n : Nat} (p : Flat (Ambient n)) (sound : Sound p) :
    p.direction ≃ₗ[F₂] (p.map projectFirst).direction :=
  LinearEquiv.ofBijective (directionsForward p) (directions_bijective p sound)

noncomputable def asTile {n : Nat} (p : Flat (Ambient n)) (sound : Sound p) : Tile n := by
  let domain := p.map projectFirst
  let equivalence := projectDirections p sound
  let slope : domain.direction →ₗ[F₂] Output n :=
    projectLast.comp (p.direction.subtype.comp equivalence.symm.toLinearMap)
  refine ⟨domain, (p.center.2, slope), ?_⟩
  intro d
  let original := equivalence.symm d
  have first := congrArg (fun d : domain.direction => d.val) (equivalence.apply_symm_apply d)
  change original.val.1 = d.val at first
  have valid := sound (p.center + original.val) (shifted_point p original)
  change p.center.2 + original.val.2 = andOutput (p.center.1 + original.val.1) at valid
  change p.center.2 + original.val.2 = andOutput (p.center.1 + d.val)
  rwa [first] at valid

def CoversGraph {n : Nat} (pieces : List (Flat (Ambient n))) : Prop :=
  ∀ x, Graph x ↔ ∃ p ∈ pieces, p.Has x

theorem graph_cover_lower {n : Nat} (pieces : List (Flat (Ambient n)))
    (covers : CoversGraph pieces) : 2 ^ n ≤ pieces.length := by
  have sound : ∀ p ∈ pieces, Sound p := fun p hp x hx => (covers x).mpr ⟨p, hp, hx⟩
  let tiles := pieces.attach.map fun p => asTile p.val (sound p.val p.property)
  have full : CoversInputs tiles := by
    intro x
    obtain ⟨piece, inList, contains⟩ := (covers (x, andOutput x)).mp rfl
    let selected : {p // p ∈ pieces} := ⟨piece, inList⟩
    refine ⟨asTile piece (sound piece inList),
      List.mem_map.mpr ⟨selected, by simp [selected], rfl⟩, ?_⟩
    exact (Flat.has_map projectFirst piece x).mpr ⟨(x, andOutput x), contains, rfl⟩
  simpa [tiles] using affine_witness_cover_lower tiles full

private def graphDirection {n : Nat} (t : Tile n) :
    t.domain.direction →ₗ[F₂] Ambient n :=
  t.domain.direction.subtype.prod t.params.2

def ofTile {n : Nat} (t : Tile n) : Flat (Ambient n) :=
  ⟨(t.domain.center, t.params.1), LinearMap.range (graphDirection t)⟩

theorem ofTile_exact {n : Nat} (t : Tile n) (x : Ambient n) :
    (ofTile t).Has x ↔ t.domain.Has x.1 ∧ Graph x := by
  constructor
  · intro contained
    obtain ⟨d, image⟩ := LinearMap.mem_range.mp contained
    have first : d.val = x.1 - t.domain.center := congrArg Prod.fst image
    have last : t.params.2 d = x.2 - t.params.1 := congrArg Prod.snd image
    have values := t.fits d
    change t.params.1 + t.params.2 d = andOutput (t.domain.center + d.val) at values
    rw [first, last] at values
    refine ⟨?_, ?_⟩
    · change x.1 - t.domain.center ∈ t.domain.direction
      rw [← first]
      exact d.property
    · change x.2 = andOutput x.1
      simpa using values
  · rintro ⟨domain, graph⟩
    change x.2 = andOutput x.1 at graph
    let d : t.domain.direction := ⟨x.1 - t.domain.center, domain⟩
    apply LinearMap.mem_range.mpr
    refine ⟨d, Prod.ext rfl ?_⟩
    have values := t.fits d
    change t.params.1 + t.params.2 d = andOutput (t.domain.center + (x.1 - t.domain.center)) at values
    have sum : t.params.1 + t.params.2 d = x.2 := by
      simpa only [add_sub_cancel, ← graph] using values
    change t.params.2 d = x.2 - t.params.1
    rw [← sum]
    abel

theorem graph_cover_attains (n : Nat) :
    ∃ pieces : List (Flat (Ambient n)), pieces.length = 2 ^ n ∧ CoversGraph pieces := by
  obtain ⟨tiles, count, full⟩ := affine_witness_cover_upper n
  refine ⟨tiles.map ofTile, by simpa using count, ?_⟩
  intro x
  constructor
  · intro graph
    obtain ⟨tile, inList, domain⟩ := full x.1
    exact ⟨ofTile tile, List.mem_map.mpr ⟨tile, inList, rfl⟩, (ofTile_exact tile x).mpr ⟨domain, graph⟩⟩
  · rintro ⟨piece, inList, contains⟩
    obtain ⟨tile, _, rfl⟩ := List.mem_map.mp inList
    exact ((ofTile_exact tile x).mp contains).2

end AffineRejectionGraph

#print axioms AffineRejectionGraph.graph_cover_lower
#print axioms AffineRejectionGraph.graph_cover_attains
