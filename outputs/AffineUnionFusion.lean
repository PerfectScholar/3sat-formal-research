import AffineUnionProjection

/-! When a two-piece exact affine cover can be reduced to one piece. -/

namespace AffineUnionFusion

open AffinePivotDefect AffineUnionProjection Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def Included (p q : Flat V) : Prop := ∀ x, p.Has x → q.Has x

theorem included_iff (p q : Flat V) :
    Included p q ↔ q.Has p.center ∧ p.direction ≤ q.direction := by
  constructor
  · intro subset
    have center := subset p.center p.center_has
    refine ⟨center, ?_⟩
    intro d hd
    have point : p.Has (p.center + d) := by
      change p.center + d - p.center ∈ p.direction
      rwa [show p.center + d - p.center = d by abel]
    have new := (q.recenter center).mp (subset _ point)
    rwa [show p.center + d - p.center = d by abel] at new
  · rintro ⟨center, le⟩ x fits
    exact (q.recenter center).mpr (le fits)

theorem ternary_iff_flat (accepts : V → Prop) :
    (∃ p : Flat V, ∀ x, p.Has x ↔ accepts x) ↔
      (∃ a, accepts a) ∧
        (∀ x y z, accepts x → accepts y → accepts z → accepts (x - y + z)) := by
  constructor
  · rintro ⟨p, exact⟩
    exact ⟨⟨p.center, (exact _).mp p.center_has⟩,
      fun x y z hx hy hz => (exact _).mp
        (p.ternary ((exact x).mpr hx) ((exact y).mpr hy) ((exact z).mpr hz))⟩
  · rintro ⟨⟨a, ha⟩, closes⟩
    let D : Submodule F₂ V :=
      { carrier := {v | accepts (a + v)}
        zero_mem' := by simpa using ha
        add_mem' := by
          intro d e hd he
          have both := closes (a + d) a (a + e) hd ha he
          change accepts (a + (d + e))
          simpa only [show a + d - a + (a + e) = a + (d + e) by abel] using both
        smul_mem' := by
          intro b x hx
          rcases bit_cases b with rfl | rfl
          · change accepts (a + (0 : F₂) • x)
            simpa using ha
          · change accepts (a + (1 : F₂) • x)
            simpa using hx }
    exact ⟨⟨a, D⟩, fun x => by
      change accepts (a + (x - a)) ↔ accepts x
      rw [show a + (x - a) = x by abel]⟩

private theorem contained_direction (p q : Flat V)
    (apart : ∀ x, p.Has x → q.Has x → False)
    (closure : ∀ x y z, (p.Has x ∨ q.Has x) → (p.Has y ∨ q.Has y) →
      (p.Has z ∨ q.Has z) → p.Has (x - y + z) ∨ q.Has (x - y + z)) :
    p.direction ≤ q.direction := by
  intro d hd
  have point : p.Has (p.center + d) := by
    change p.center + d - p.center ∈ p.direction
    rwa [show p.center + d - p.center = d by abel]
  have combined := closure q.center p.center (p.center + d)
    (Or.inr q.center_has) (Or.inl p.center_has) (Or.inl point)
  rw [show q.center - p.center + (p.center + d) = q.center + d by abel] at combined
  rcases combined with left | right
  · have forbidden := p.ternary left point p.center_has
    rw [show q.center + d - (p.center + d) + p.center = q.center by abel] at forbidden
    exact False.elim (apart _ forbidden q.center_has)
  · change q.center + d - q.center ∈ q.direction at right
    rwa [show q.center + d - q.center = d by abel] at right

private theorem translated_union (p q : Flat V) (same : p.direction = q.direction) :
    ∃ r : Flat V, ∀ x, r.Has x ↔ p.Has x ∨ q.Has x := by
  let step := q.center - p.center
  let extra := Submodule.span F₂ ({step} : Set V)
  refine ⟨⟨p.center, p.direction ⊔ extra⟩, fun x => ?_⟩
  change x - p.center ∈ p.direction ⊔ extra ↔ _
  constructor
  · intro member
    obtain ⟨u, hu, v, hv, sum⟩ := Submodule.mem_sup.mp member
    obtain ⟨bit, eq⟩ := Submodule.mem_span_singleton.mp hv
    rcases bit_cases bit with rfl | rfl
    · have zero : v = 0 := by simpa using eq.symm
      have ueq : u = x - p.center := by simpa only [zero, add_zero] using sum
      apply Or.inl
      change x - p.center ∈ p.direction
      rwa [← ueq]
    · have value : v = step := by simpa using eq.symm
      have reads : x - q.center = u := by
        rw [value] at sum
        change u + (q.center - p.center) = x - p.center at sum
        calc
          x - q.center = (x - p.center) - (q.center - p.center) := by abel
          _ = u + (q.center - p.center) - (q.center - p.center) := by rw [← sum]
          _ = u := add_sub_cancel_right _ _
      apply Or.inr
      change x - q.center ∈ q.direction
      rwa [reads, ← same]
  · rintro (inside | inside)
    · exact Submodule.mem_sup_left inside
    · have inDirection : x - q.center ∈ p.direction := by rw [same]; exact inside
      exact Submodule.mem_sup.mpr ⟨x - q.center, inDirection,
        step, Submodule.subset_span (Set.mem_singleton_iff.mpr rfl), by
          change x - q.center + (q.center - p.center) = x - p.center
          abel⟩

theorem fuse_iff (p q : Flat V) :
    (∃ r : Flat V, ∀ x, r.Has x ↔ p.Has x ∨ q.Has x) ↔
      Included p q ∨ Included q p ∨ p.direction = q.direction := by
  classical
  constructor
  · rintro ⟨r, represents⟩
    by_cases pSub : Included p q
    · exact Or.inl pSub
    by_cases qSub : Included q p
    · exact Or.inr (Or.inl qSub)
    have closure := ((ternary_iff_flat (fun x => p.Has x ∨ q.Has x)).mp ⟨r, represents⟩).2
    obtain ⟨a, inP, outQ⟩ : ∃ a, p.Has a ∧ ¬ q.Has a := by simpa [Included] using pSub
    obtain ⟨b, inQ, outP⟩ : ∃ b, q.Has b ∧ ¬ p.Has b := by simpa [Included] using qSub
    have apart : ∀ x, p.Has x → q.Has x → False := by
      intro c pc qc
      rcases closure a c b (Or.inl inP) (Or.inl pc) (Or.inr inQ) with left | right
      · have hb := p.ternary left inP pc
        rw [show a - c + b - a + c = b by abel] at hb
        exact outP hb
      · have ha := q.ternary right inQ qc
        rw [show a - c + b - b + c = a by abel] at ha
        exact outQ ha
    refine Or.inr (Or.inr (le_antisymm (contained_direction p q apart closure) ?_))
    exact contained_direction q p (fun x hq hp => apart x hp hq)
      (fun x y z hx hy hz => by
        simpa only [or_comm] using closure x y z
          (Or.comm.mp hx) (Or.comm.mp hy) (Or.comm.mp hz))
  · rintro (subset | subset | same)
    · exact ⟨q, fun x => ⟨Or.inr, fun cases => cases.elim (subset x) id⟩⟩
    · exact ⟨p, fun x => ⟨Or.inl, fun cases => cases.elim id (subset x)⟩⟩
    · exact translated_union p q same

end AffineUnionFusion

#print axioms AffineUnionFusion.included_iff
#print axioms AffineUnionFusion.ternary_iff_flat
#print axioms AffineUnionFusion.fuse_iff
