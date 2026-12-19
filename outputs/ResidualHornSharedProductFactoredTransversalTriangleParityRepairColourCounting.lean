import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourModels

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Proper adjacent)
open ColourApexFold.SquareParityPadding (Scoped)
open AffineClauseVolume (Bits mem_worlds)
open ConditionalMass (surviving)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key key_eq scope_mem in_scope)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard)

set_option maxRecDepth 19000
set_option maxHeartbeats 3100000

abbrev Vertices (g : ColourGraph) := ↥g.1.toFinset
abbrev Paint (g : ColourGraph) := Vertices g → Color

def colourNames (g : ColourGraph) : Finset Nat := (XORSAT.labels (colourQuery g).1).toFinset

noncomputable def colourings (g : ColourGraph) : Finset (Paint g) := by
  classical exact Finset.univ.filter (fun p => ∀ v u : Vertices g, adjacent g v u = true → p v ≠ p u)

noncomputable def colourWorlds (g : ColourGraph) : Finset (Bits (colourNames g)) :=
  surviving (colourNames g) (colourQuery g).1 (colourQuery g).2

private theorem member_names {g : ColourGraph} {x : Nat} :
    x ∈ colourNames g ↔ ∃ v : Vertices g, ∃ c : Color, key v c = x := by
  constructor
  · intro name
    obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp (List.mem_toFinset.mp name)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨c,read⟩ := scope_mem.mp hx
    exact ⟨⟨v,List.mem_toFinset.mpr (List.mem_dedup.mp hv)⟩,c,read.symm⟩
  · rintro ⟨v,c,rfl⟩
    have listed : v.val ∈ g.1 := List.mem_toFinset.mp v.property
    exact List.mem_toFinset.mpr (XORSAT.mem_labels.mpr
      ⟨colourEquation v,List.mem_map_of_mem (List.mem_dedup.mpr listed),in_scope v c⟩)

private theorem key_name {g : ColourGraph} (v : Vertices g) (c : Color) : key v c ∈ colourNames g :=
  member_names.mpr ⟨v,c,rfl⟩

private theorem member_worlds {g : ColourGraph} {x : Bits (colourNames g)} :
    x ∈ colourWorlds g ↔ ColourModel g (AffineClauseVolume.extend (colourNames g) x) := by
  unfold colourWorlds surviving ColourModel
  rw [Finset.mem_filter,mem_worlds]

theorem member_colours {g : ColourGraph} {p : Paint g} :
    p ∈ colourings g ↔ ∀ v u : Vertices g, adjacent g v u = true → p v ≠ p u := by
  classical simp [colourings]

private noncomputable def decodeColour {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    (x : ↥(colourWorlds g)) : Paint g :=
  fun v => (colour_model_decodes covered incident (member_worlds.mp x.property)).choose v

private theorem decode_colour_key {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    (x : ↥(colourWorlds g)) (v : Vertices g) (c : Color) :
    x.val ⟨key v c,key_name v c⟩ = decide (c ≠ decodeColour covered incident x v) := by
  have fit := (colour_model_decodes covered incident (member_worlds.mp x.property)).choose_spec.2
    v.val (List.mem_toFinset.mp v.property) c
  rw [AffineClauseVolume.extend,dite_eq_left (key_name v c)] at fit
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    exact decide_eq_true (show c ≠ decodeColour covered incident x v from of_decide_eq_true (fit.symm.trans yes))
  · intro yes
    exact fit.trans (decide_eq_true (show c ≠ decodeColour covered incident x v from of_decide_eq_true yes))

private noncomputable def decodePaint {g : ColourGraph} (covered : Scoped g) (incident : Incident g)
    (x : ↥(colourWorlds g)) : ↥(colourings g) := by
  refine ⟨decodeColour covered incident x,member_colours.mpr ?_⟩
  intro v u link
  exact (colour_model_decodes covered incident (member_worlds.mp x.property)).choose_spec.1
    v.val (List.mem_toFinset.mp v.property) u.val (List.mem_toFinset.mp u.property) link

private noncomputable def colourBit {g : ColourGraph} (p : Paint g) (x : Nat) : Bool := by
  classical exact decide (∃ v : Vertices g, ∃ c : Color,key v c = x ∧ c ≠ p v)

private theorem colour_bit_key {g : ColourGraph} (p : Paint g) (v : Vertices g) (c : Color) :
    colourBit p (key v c) = decide (c ≠ p v) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [colourBit,decide_eq_true_eq]
  constructor
  · rintro ⟨u,d,read,away⟩
    obtain ⟨sameVD,sameCol⟩ := key_eq.mp read
    have same : u = v := Subtype.ext sameVD
    subst u
    subst d
    exact away
  · exact fun different => ⟨v,c,rfl,different⟩

private noncomputable def encodePaint {g : ColourGraph} (covered : Scoped g) (p : ↥(colourings g)) :
    ↥(colourWorlds g) := by
  let a : Bits (colourNames g) := fun k => colourBit p.val k.val
  let paint (v : Nat) : Color := if hv : v ∈ g.1.toFinset then p.val ⟨v,hv⟩ else 0
  have isProper : Proper g paint := by
    intro v hv u hu link
    have inV := List.mem_toFinset.mpr hv
    have inU := List.mem_toFinset.mpr hu
    simpa only [paint,dite_eq_left inV,dite_eq_left inU] using
      member_colours.mp p.property ⟨v,inV⟩ ⟨u,inU⟩ link
  refine ⟨a,member_worlds.mpr (colour_model_encodes covered isProper ?_)⟩
  intro v hv c
  let vertex : Vertices g := ⟨v,List.mem_toFinset.mpr hv⟩
  have present : key v c ∈ colourNames g := key_name vertex c
  have listed : v ∈ g.1.toFinset := vertex.property
  simpa only [paint,a,AffineClauseVolume.extend,dite_eq_left present,dite_eq_left listed] using
    colour_bit_key p.val vertex c

noncomputable def colour_worlds_equiv {g : ColourGraph} (covered : Scoped g) (incident : Incident g) :
    ↥(colourWorlds g) ≃ ↥(colourings g) where
  toFun := decodePaint covered incident
  invFun := encodePaint covered
  left_inv x := by
    apply Subtype.ext
    funext name
    obtain ⟨v,c,read⟩ := member_names.mp name.property
    have equal : (⟨key v c,key_name v c⟩ : ↥(colourNames g)) = name := Subtype.ext read
    rw [← equal]
    exact (colour_bit_key (decodeColour covered incident x) v c).trans
      (decode_colour_key covered incident x v c).symm
  right_inv p := by
    apply Subtype.ext
    funext v
    change decodeColour covered incident (encodePaint covered p) v = p.val v
    have before := colour_bit_key p.val v (p.val v)
    have after := decode_colour_key covered incident (encodePaint covered p) v (p.val v)
    change colourBit p.val (key v (p.val v)) = _ at after
    rw [before] at after
    by_contra different
    simp [Ne.symm different] at after

theorem exact_survival_counts_colourings {g : ColourGraph} (covered : Scoped g) (incident : Incident g) :
    (surviving (colourNames g) (colourQuery g).1 (colourQuery g).2).card = (colourings g).card := by
  change (colourWorlds g).card = (colourings g).card
  simpa only [Fintype.card_coe] using Fintype.card_congr (colour_worlds_equiv covered incident)

theorem raw_hard_surviving_count (g : Standard) :
    (surviving (colourNames (sourceGraph g)) (paritySource (rawHardImage g)).1
      (paritySource (rawHardImage g)).2).card = (colourings (sourceGraph g)).card := by
  rw [raw_hard_source]
  exact exact_survival_counts_colourings (source_scope g) (source_incident g)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
