import ResidualColourTwoPortBounded

namespace CanonicalResidual.ColourApexFold.TileMask

open TwoPortProjection (Phase Enclosed interior exterior interior_member exterior_member rewrite)

def mask (g : Graph) (r : List Nat) : Graph :=
  (g.1,g.2.filter fun e => r.contains e.1 || r.contains e.2)

theorem adjacent_mask {g : Graph} {r : List Nat} {x y : Nat} :
    adjacent (mask g r) x y = true ↔ adjacent g x y = true ∧ (x ∈ r ∨ y ∈ r) := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with first | last
    · obtain ⟨old,hit⟩ := List.mem_filter.mp first
      exact ⟨adjacent_iff.mpr (.inl old),(Bool.or_eq_true_iff.mp hit).imp List.contains_iff_mem.mp List.contains_iff_mem.mp⟩
    · obtain ⟨old,hit⟩ := List.mem_filter.mp last
      exact ⟨adjacent_iff.mpr (.inr old),((Bool.or_eq_true_iff.mp hit).imp
        List.contains_iff_mem.mp List.contains_iff_mem.mp).symm⟩
  · rintro ⟨edge,side⟩
    have test (a b : Nat) (hit : a ∈ r ∨ b ∈ r) : (r.contains a || r.contains b) = true :=
      Bool.or_eq_true_iff.mpr (hit.imp List.contains_iff_mem.mpr List.contains_iff_mem.mpr)
    rcases adjacent_iff.mp edge with first | last
    · exact adjacent_iff.mpr (.inl (List.mem_filter.mpr ⟨first,test x y side⟩))
    · exact adjacent_iff.mpr (.inr (List.mem_filter.mpr ⟨last,test y x side.symm⟩))

def patch (g : Graph) (ports : Edge) (r : List Nat) : Graph := interior (mask g r) ports r

theorem colourable_split_masked {g : Graph} {p : Edge} {r : List Nat} (closed : Enclosed g p r) :
    Colourable g 3 ↔ ∃ f : Nat → Fin 3,Proper (exterior g r) f ∧ Phase (mask g r) p r (decide (f p.1 = f p.2)) := by
  have maskedClosed : Enclosed (mask g r) p r :=
    ⟨closed.primary,closed.secondary,closed.distinct,closed.contained,closed.primaryOutside,closed.secondaryOutside,
      fun x hx y hy edge => closed.isolated x hx y hy (adjacent_mask.mp edge).1⟩
  have disjointOutside (paint : Nat → Fin 3) : Proper (exterior (mask g r) r) paint := by
    intro x hx y hy edge
    have hit := (adjacent_mask.mp ((induced_adjacent (g := mask g r) hx hy).symm.trans edge)).2
    exact (hit.elim (exterior_member.mp hx).2 (exterior_member.mp hy).2).elim
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨paint,TwoPortProjection.restrict_exterior proper,?_⟩
    have maskedFit : Proper (mask g r) paint := fun x hx y hy edge => proper x hx y hy (adjacent_mask.mp edge).1
    exact ((TwoPortProjection.exterior_models_exact maskedClosed paint).mpr ⟨paint,maskedFit,fun _ _ => rfl⟩).2
  · rintro ⟨paint,fit,inside⟩
    obtain ⟨f,proper,agrees⟩ := (TwoPortProjection.exterior_models_exact maskedClosed paint).mp
      ⟨disjointOutside paint,inside⟩
    refine ⟨f,?_⟩
    intro x hx y hy edge
    by_cases xIn : x ∈ r
    · exact proper x hx y hy (adjacent_mask.mpr ⟨edge,.inl xIn⟩)
    by_cases yIn : y ∈ r
    · exact proper x hx y hy (adjacent_mask.mpr ⟨edge,.inr yIn⟩)
    have a : x ∈ (exterior g r).1 := exterior_member.mpr ⟨hx,xIn⟩
    have b : y ∈ (exterior g r).1 := exterior_member.mpr ⟨hy,yIn⟩
    have fa := agrees x a
    have fb := agrees y b
    rw [fa,fb]
    exact fit x a y b ((induced_adjacent (g := g) a b).trans edge)

theorem rewrite_masked_exact {g : Graph} {p : Edge} {r : List Nat} (closed : Enclosed g p r)
    {same different : Bool} (eqPhase : same = true ↔ Phase (mask g r) p r true)
    (nePhase : different = true ↔ Phase (mask g r) p r false) :
    PairQuotient.Feasible (rewrite g p r same different) ↔ Colourable g 3 := by
  have a : p.1 ∈ (exterior g r).1 := exterior_member.mpr ⟨closed.primary,closed.primaryOutside⟩
  have b : p.2 ∈ (exterior g r).1 := exterior_member.mpr ⟨closed.secondary,closed.secondaryOutside⟩
  have explicit (f : Nat → Fin 3) : Phase (mask g r) p r (decide (f p.1 = f p.2)) ↔
      (if f p.1 = f p.2 then same else different) = true := by
    by_cases equal : f p.1 = f p.2
    · simpa [equal] using eqPhase.symm
    · simpa [equal] using nePhase.symm
  rw [colourable_split_masked closed]
  simp only [explicit]
  cases same <;> cases different
  · simp [rewrite,PairQuotient.Feasible]
  · have exact' := (PairQuotient.normalize_exact _ 3).trans (PairQuotient.add_exact a b 3)
    simpa [rewrite,PairQuotient.Feasible] using exact'
  · have exact' := (PairQuotient.normalize_exact _ 3).trans
      (PairQuotient.identify_exact (TwoPortProjection.exterior_scoped g r) a closed.distinct 3)
    simpa [rewrite,PairQuotient.Feasible] using exact'
  · simpa [rewrite,PairQuotient.Feasible,Colourable] using PairQuotient.normalize_exact (exterior g r) 3

end CanonicalResidual.ColourApexFold.TileMask
