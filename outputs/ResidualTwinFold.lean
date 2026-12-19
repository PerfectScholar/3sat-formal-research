import ResidualPhaseProjection

/-! Exact folding of two clauses with a shared body and opposite tails. -/
namespace CanonicalResidual.Twin

open Cslib.Logic.PL Finset

def opposite (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def mate (c : Row) (l : Literal Nat) : Row := insert (opposite l) (c.erase l)

def marked (f : Key) (c : Row) : Row := c.filter fun l => mate c l ∈ f

def bodies (f : Key) : Key := f.biUnion fun c => (marked f c).image c.erase

theorem mem_bodies {d : Row} {f : Key} :
    d ∈ bodies f ↔ ∃ c ∈ f, ∃ l ∈ c, mate c l ∈ f ∧ c.erase l = d := by
  simp [bodies,marked,and_assoc]

theorem holds_body {f : Key} {c : Row} {l : Literal Nat} {a : Nat → Bool}
    (good : Holds a f) (old : c ∈ f) (pair : mate c l ∈ f) :
    ∃ v ∈ c.erase l, a v.1 = v.2 := by
  by_cases hit : a l.1 = l.2
  · obtain ⟨w,hw,phase⟩ := good _ pair
    rcases Finset.mem_insert.mp hw with rfl | inBody
    · have value : a l.1 = (!l.2) := phase
      rw [hit] at value
      cases eq : l.2 <;> simp [eq] at value
    · exact ⟨w,inBody,phase⟩
  · obtain ⟨w,hw,phase⟩ := good _ old
    exact ⟨w,Finset.mem_erase.mpr ⟨fun eq => hit (eq ▸ phase),hw⟩,phase⟩

def fold (f : Key) : Key := minimal (f ∪ bodies f)

theorem fold_holds (f : Key) (a : Nat → Bool) : Holds a (fold f) ↔ Holds a f := by
  rw [fold,holds_minimal]
  constructor
  · exact fun model c hc => model c (Finset.mem_union_left _ hc)
  · intro model c hc
    rcases Finset.mem_union.mp hc with original | new
    · exact model c original
    · obtain ⟨row,old,l,_,pair,rfl⟩ := mem_bodies.mp new
      exact holds_body model old pair

theorem fold_sat (f : Key) : Sat (fold f) ↔ Sat f := exists_congr (fold_holds f)

theorem bodies_count (f : Key) (w : Nat) (width : ∀ row ∈ f, row.card ≤ w) :
    (bodies f).card ≤ f.card*w := by
  apply Finset.card_biUnion_le_card_mul
  intro row present
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (width row present)

theorem fold_count (f : Key) (w : Nat) (width : ∀ row ∈ f, row.card ≤ w) :
    (fold f).card ≤ f.card*(w+1) := by
  have sub := Finset.card_le_card (minimal_subset (f ∪ bodies f))
  have union := Finset.card_union_le f (bodies f)
  have bodies := bodies_count f w width
  rw [Nat.mul_succ]
  exact sub.trans (union.trans (by omega))

theorem fold_active (f : Key) : vars (fold f) ⊆ vars f := by
  intro v active
  obtain ⟨d,hd,s,present⟩ := mem_vars.mp active
  rcases Finset.mem_union.mp (minimal_subset _ hd) with old | new
  · exact mem_vars.mpr ⟨d,old,s,present⟩
  · obtain ⟨c,hc,l,_,_,rfl⟩ := mem_bodies.mp new
    exact mem_vars.mpr ⟨c,hc,s,(Finset.mem_erase.mp present).2⟩

theorem fold_width (f : Key) {w : Nat} (width : ∀ c ∈ f, c.card ≤ w) :
    ∀ c ∈ fold f, c.card ≤ w := by
  intro c hc
  rcases Finset.mem_union.mp (minimal_subset _ hc) with old | new
  · exact width _ old
  · obtain ⟨r,hr,l,_,_,rfl⟩ := mem_bodies.mp new
    exact (Finset.card_erase_le).trans (width _ hr)

theorem fold_strict_width (f : Key) {w : Nat} (width : ∀ c ∈ f, c.card ≤ w)
    (paired : ∀ c ∈ f, c.card = w → ∃ l ∈ c, mate c l ∈ f) :
    ∀ c ∈ fold f, c.card < w := by
  intro c hc
  rcases Finset.mem_union.mp (minimal_subset _ hc) with old | new
  · by_contra stuck
    have eq : c.card = w := by have := width c old; omega
    obtain ⟨l,hl,opp⟩ := paired c old eq
    have body : c.erase l ∈ f ∪ bodies f := Finset.mem_union_right _
      (mem_bodies.mpr ⟨c,old,l,hl,opp,rfl⟩)
    have strict : c.erase l ⊂ c := Finset.erase_ssubset hl
    exact (Finset.mem_filter.mp hc).2 ⟨_,body,strict⟩
  · obtain ⟨r,hr,l,hl,_,rfl⟩ := mem_bodies.mp new
    exact (Finset.card_erase_lt_of_mem hl).trans_le (width _ hr)

theorem mate_names {c : Row} {l : Literal Nat} (present : l ∈ c) :
    Obligation.names (mate c l) = Obligation.names c := by
  rw [mate,Obligation.names_insert]
  change insert l.1 (Obligation.names (c.erase l)) = Obligation.names c
  rw [← Obligation.names_insert l,Finset.insert_erase present]

theorem mate_diff {c : Row} {l : Literal Nat} (present : l ∈ c) : mate c l ≠ c := by
  intro eq
  have seen : l ∈ mate c l := eq.symm ▸ present
  rcases Finset.mem_insert.mp seen with same | smaller
  · have bit := congrArg Prod.snd same
    cases h : l.2 <;> simp [opposite,h] at bit
  · exact Finset.notMem_erase _ _ smaller

theorem bodies_empty_of_unique {f : Key}
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    bodies f = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d seen
  obtain ⟨c,hc,l,hl,pair,_⟩ := mem_bodies.mp seen
  exact mate_diff hl (unique _ pair _ hc (mate_names hl))

theorem fold_fixed_of_unique {f : Key} {w : Nat}
    (uniform : ∀ r ∈ f, r.card = w)
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    fold f = f := by
  rw [fold,bodies_empty_of_unique unique,Finset.union_empty]
  apply Finset.filter_true_of_mem
  intro r hr
  rintro ⟨d,hd,strict⟩
  have lt := Finset.card_lt_card strict
  rw [uniform _ hr,uniform _ hd] at lt
  omega

end CanonicalResidual.Twin

#print axioms CanonicalResidual.Twin.fold_holds
#print axioms CanonicalResidual.Twin.fold_count
#print axioms CanonicalResidual.Twin.fold_strict_width
#print axioms CanonicalResidual.Twin.fold_fixed_of_unique
