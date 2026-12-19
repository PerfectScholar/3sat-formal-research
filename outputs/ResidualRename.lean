import ResidualResolution

/-! Canonical resolution commutes with injective changes of variable names. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

def litMap (e : Nat ↪ Nat) : Literal Nat ↪ Literal Nat :=
  ⟨fun l => (e l.1, l.2), by
    rintro ⟨v,s⟩ ⟨w,t⟩ h
    change (e v,s) = (e w,t) at h
    exact Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩

def rename (e : Nat ↪ Nat) (f : Key) : Key := f.map (Finset.mapEmbedding (litMap e)).toEmbedding

theorem mem_rename {e : Nat ↪ Nat} {f : Key} {r : Row} :
    r ∈ rename e f ↔ ∃ d ∈ f, d.map (litMap e) = r := Finset.mem_map

@[simp] theorem mem_mapped_lit (e : Nat ↪ Nat) {r : Row} (v : Nat) (s : Bool) :
    (e v, s) ∈ r.map (litMap e) ↔ (v, s) ∈ r := by
  change (litMap e (v,s)) ∈ r.map (litMap e) ↔ (v,s) ∈ r
  constructor
  · rintro h
    obtain ⟨l, hl, eq⟩ := Finset.mem_map.mp h
    exact (litMap e).injective eq ▸ hl
  · exact fun h => Finset.mem_map.mpr ⟨(v,s), h, rfl⟩

theorem tautological_map (e : Nat ↪ Nat) (r : Row) :
    Tautological (r.map (litMap e)) ↔ Tautological r := by
  constructor
  · rintro ⟨l, src, opp⟩
    obtain ⟨⟨v,s⟩, hv, rfl⟩ := Finset.mem_map.mp src
    have opp' : (e v, !s) ∈ r.map (litMap e) := opp
    exact ⟨(v,s), hv, (mem_mapped_lit e v (!s)).mp opp'⟩
  · rintro ⟨⟨v,s⟩, src, opp⟩
    exact ⟨(e v,s), (mem_mapped_lit e v s).mpr src, (mem_mapped_lit e v (!s)).mpr opp⟩

private theorem map_strip (e : Nat ↪ Nat) (r : Row) (v : Nat) :
    (r.map (litMap e)).filter (fun l => l.1 ≠ e v) =
      (r.filter fun l => l.1 ≠ v).map (litMap e) := by
  ext l
  constructor
  · intro here
    obtain ⟨mapped, away⟩ := Finset.mem_filter.mp here
    obtain ⟨⟨u,s⟩, hp, rfl⟩ := Finset.mem_map.mp mapped
    exact Finset.mem_map.mpr ⟨(u,s), Finset.mem_filter.mpr ⟨hp, fun same => away (congrArg e same)⟩, rfl⟩
  · intro here
    obtain ⟨⟨u,s⟩, orig, rfl⟩ := Finset.mem_map.mp here
    obtain ⟨hp, away⟩ := Finset.mem_filter.mp orig
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨(u,s), hp, rfl⟩, fun same => away (e.injective same)⟩

private theorem side_rename (e : Nat ↪ Nat) (f : Key) (v : Nat) (s : Bool) :
    side (rename e f) (e v) s = rename e (side f v s) := by
  ext r
  rw [mem_side, mem_rename]
  constructor
  · rintro ⟨c, hc, pos, opp, same⟩
    obtain ⟨p, hp, rfl⟩ := mem_rename.mp hc
    rw [map_strip] at same
    exact ⟨_, mem_side.mpr ⟨p, hp, (mem_mapped_lit e v s).mp pos,
      fun h => opp ((mem_mapped_lit e v (!s)).mpr h), rfl⟩, same⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨p, hp, pos, opp, rfl⟩ := mem_side.mp hd
    exact ⟨_, mem_rename.mpr ⟨p, hp, rfl⟩, (mem_mapped_lit e v s).mpr pos,
      fun h => opp ((mem_mapped_lit e v (!s)).mp h), map_strip e p v⟩

private theorem rename_union (e : Nat ↪ Nat) (f g : Key) :
    rename e (f ∪ g) = rename e f ∪ rename e g := by
  simp [rename, Finset.map_union]

theorem project_rename (e : Nat ↪ Nat) (f : Key) (v : Nat) :
    project (rename e f) (e v) = rename e (project f v) := by
  unfold project
  rw [rename_union]
  congr 1
  · ext r
    constructor
    · intro here
      obtain ⟨member, no⟩ := Finset.mem_filter.mp here
      obtain ⟨p, hp, rfl⟩ := mem_rename.mp member
      exact mem_rename.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,
        fun used => no.1 ((mem_mapped_lit e v true).mpr used),
        fun used => no.2 ((mem_mapped_lit e v false).mpr used)⟩, rfl⟩
    · rintro here
      obtain ⟨p, hp, rfl⟩ := mem_rename.mp here
      obtain ⟨old, no⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨mem_rename.mpr ⟨p, old, rfl⟩,
        fun yes => no.1 ((mem_mapped_lit e v true).mp yes),
        fun yes => no.2 ((mem_mapped_lit e v false).mp yes)⟩
  · ext r
    rw [mem_resolvents, side_rename, side_rename, mem_rename]
    constructor
    · rintro ⟨⟨p, hp, q, hq, rfl⟩, no⟩
      obtain ⟨x, hx, rfl⟩ := mem_rename.mp hp
      obtain ⟨y, hy, rfl⟩ := mem_rename.mp hq
      rw [← Finset.map_union] at no ⊢
      exact ⟨x ∪ y, mem_resolvents.mpr ⟨⟨x,hx,y,hy,rfl⟩,
        fun ht => no ((tautological_map e _).mpr ht)⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨⟨x,hx,y,hy,rfl⟩, no⟩ := mem_resolvents.mp hd
      exact ⟨⟨_, mem_rename.mpr ⟨x,hx,rfl⟩, _, mem_rename.mpr ⟨y,hy,rfl⟩,
        (Finset.map_union (f := litMap e) _ _).symm⟩, fun ht => no ((tautological_map e _).mp ht)⟩

theorem elimination_rename (e : Nat ↪ Nat) (f : Key) (v : Nat) :
    eliminate (rename e f) (e v) = rename e (eliminate f v) := by
  unfold eliminate
  rw [project_rename]
  let g := project f v
  change minimal (rename e g) = rename e (minimal g)
  ext r
  constructor
  · intro here
    obtain ⟨inRenamed, minimalR⟩ := Finset.mem_filter.mp here
    obtain ⟨p, hp, rfl⟩ := mem_rename.mp inRenamed
    apply mem_rename.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    rintro ⟨q, hq, sub⟩
    exact minimalR ⟨q.map (litMap e), mem_rename.mpr ⟨q,hq,rfl⟩, (Finset.map_ssubset_map).mpr sub⟩
  · intro here
    obtain ⟨p, hp, rfl⟩ := mem_rename.mp here
    obtain ⟨member, minP⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨mem_rename.mpr ⟨p,member,rfl⟩, ?_⟩
    rintro ⟨r, hr, sub⟩
    obtain ⟨q, hq, rfl⟩ := mem_rename.mp hr
    exact minP ⟨q,hq,(Finset.map_ssubset_map).mp sub⟩

theorem holds_rename (e : Nat ↪ Nat) (f : Key) (a : Nat → Bool) :
    Holds a (rename e f) ↔ Holds (a ∘ e) f := by
  constructor
  · intro model r hr
    obtain ⟨l, hl, value⟩ := model _ (mem_rename.mpr ⟨r,hr,rfl⟩)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hl
    exact ⟨q, hq, value⟩
  · intro model r hr
    obtain ⟨q, hq, rfl⟩ := mem_rename.mp hr
    obtain ⟨l, hl, value⟩ := model q hq
    exact ⟨litMap e l, Finset.mem_map.mpr ⟨l,hl,rfl⟩, value⟩

end CanonicalResidual

#print axioms CanonicalResidual.elimination_rename
#print axioms CanonicalResidual.holds_rename
