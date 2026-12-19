import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairOnePort

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1500000

abbrev CutMargin := Int × Int

def margins (q : Network) (s : Nat → Bool) : CutMargin :=
  ((mass q.1 s : Int)-capacity q.2 s,(mass q.1 (fun v => !s v) : Int)-capacity q.2 s)

def addMargins (a b : CutMargin) : CutMargin := (a.1+b.1,a.2+b.2)

def Profiles (q : Network) (boundary : List Nat) (pins : Nat → Bool) : Set CutMargin :=
  {p | ∃ s : Nat → Bool, (∀ v ∈ boundary, s v = pins v) ∧ margins q s = p}

def MeetsWithin (boundary : List Nat) (a b : Network) : Prop :=
  ∀ v ∈ names a, v ∈ names b → v ∈ boundary

def Dominates (a b : CutMargin) : Prop := b.1 ≤ a.1 ∧ b.2 ≤ a.2

def IsViolation (p : CutMargin) : Prop := 0 < p.1 ∧ 0 < p.2

theorem margins_join (a b : Network) (s : Nat → Bool) :
    margins (joinNetwork a b) s = addMargins (margins a s) (margins b s) := by
  simp only [margins,joinNetwork,mass_append,capacity_append,Nat.cast_add,addMargins]
  exact Prod.ext (by omega) (by omega)

private theorem margins_equal_on_names (q : Network) {a b : Nat → Bool} (hm : ∀ v ∈ names q, a v = b v) :
    margins q a = margins q b := by
  have first := cut_fields_congr_names q hm
  have second := cut_fields_congr_names q (fun v hv => congrArg Bool.not (hm v hv))
  simp only [margins,first.1,first.2,second.1]

theorem profiles_join_exact {a b : Network} {boundary : List Nat} {pins : Nat → Bool}
    (overlap : MeetsWithin boundary a b) (p : CutMargin) :
    p ∈ Profiles (joinNetwork a b) boundary pins ↔
      ∃ x ∈ Profiles a boundary pins, ∃ y ∈ Profiles b boundary pins, addMargins x y = p := by
  constructor
  · rintro ⟨s,face,exact⟩
    exact ⟨margins a s,⟨s,face,rfl⟩,margins b s,⟨s,face,rfl⟩,(margins_join a b s).symm.trans exact⟩
  · rintro ⟨x,⟨s,first,rfl⟩,y,⟨t,second,rfl⟩,rfl⟩
    classical
    let u (v : Nat) := if v ∈ boundary then pins v else if v ∈ names a then s v else t v
    have al : ∀ v ∈ names a, u v = s v := by
      intro v hv
      by_cases face : v ∈ boundary
      · simp [u,face,first v face]
      · simp [u,face,hv]
    have bl : ∀ v ∈ names b, u v = t v := by
      intro v hv
      by_cases face : v ∈ boundary
      · simp [u,face,second v face]
      · have outside : v ∉ names a := fun h => face (overlap v h hv)
        simp [u,face,outside]
    exact ⟨u,fun v hv => by simp [u,hv],
      (margins_join a b u).trans (by rw [margins_equal_on_names a al,margins_equal_on_names b bl])⟩

theorem margins_violate (q : Network) (s : Nat → Bool) : IsViolation (margins q s) ↔ violates q s := by
  simp only [IsViolation,margins,violates,lt_min_iff,sub_pos]
  exact and_congr (Int.ofNat_lt) (Int.ofNat_lt)

theorem replacement_preserves_violation {larger smaller extra : CutMargin}
    (enough : Dominates larger smaller) (bad : IsViolation (addMargins smaller extra)) :
    IsViolation (addMargins larger extra) := by
  obtain ⟨a,b⟩ := enough
  obtain ⟨c,d⟩ := bad
  exact ⟨by dsimp only [addMargins] at *; omega,by dsimp only [addMargins] at *; omega⟩

theorem exact_with_dominating_subset {a b : Network} {boundary : List Nat} {pins : Nat → Bool}
    (overlap : MeetsWithin boundary a b) {retained : Set CutMargin}
    (within : retained ⊆ Profiles a boundary pins)
    (covers : ∀ p ∈ Profiles a boundary pins, ∃ r ∈ retained, Dominates r p) :
    (∃ s : Nat → Bool, (∀ v ∈ boundary, s v = pins v) ∧ violates (joinNetwork a b) s) ↔
      ∃ x ∈ retained, ∃ y ∈ Profiles b boundary pins, IsViolation (addMargins x y) := by
  constructor
  · rintro ⟨s,face,bad⟩
    have hit : margins (joinNetwork a b) s ∈ Profiles (joinNetwork a b) boundary pins := ⟨s,face,rfl⟩
    obtain ⟨x,hx,y,hy,eq⟩ := (profiles_join_exact overlap _).mp hit
    obtain ⟨r,hr,dominant⟩ := covers x hx
    have source := (margins_violate (joinNetwork a b) s).mpr bad
    rw [← eq] at source
    exact ⟨r,hr,y,hy,replacement_preserves_violation dominant source⟩
  · rintro ⟨x,hx,y,hy,bad⟩
    obtain ⟨s,face,eq⟩ := (profiles_join_exact overlap _).mpr ⟨x,within hx,y,hy,rfl⟩
    rw [← eq] at bad
    exact ⟨s,face,(margins_violate (joinNetwork a b) s).mp bad⟩

#print axioms profiles_join_exact
#print axioms replacement_preserves_violation
#print axioms exact_with_dominating_subset

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
