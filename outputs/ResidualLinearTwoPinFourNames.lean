import ResidualLinearTwoPinHall

namespace CanonicalResidual.LinearTwoPinMinimum

open Cslib.Logic.PL Finset DistinctSupports

private theorem three_sign_pairs (first second third : Bool × Bool) :
    ∃ a b : Bool, (a = first.1 ∨ b = first.2) ∧ (a = second.1 ∨ b = second.2) ∧
      (a = third.1 ∨ b = third.2) := by
  let missed := ({(!first.1,!first.2),(!second.1,!second.2),(!third.1,!third.2)} : Finset (Bool × Bool))
  have count : missed.card ≤ 3 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans ?_) 1)
    simp
  have total : (univ : Finset (Bool × Bool)).card = 4 := by decide
  have remains : ((univ : Finset (Bool × Bool)) \ missed).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),total]
    omega
  obtain ⟨⟨a,b⟩,h⟩ := remains
  have avoids := (Finset.mem_sdiff.mp h).2
  have hit (p : Bool × Bool) (present : (!p.1,!p.2) ∈ missed) : a = p.1 ∨ b = p.2 := by
    rcases p with ⟨u,v⟩
    by_contra none
    push Not at none
    have ea : a = !u := by cases u <;> cases a <;> simp_all
    have eb : b = !v := by cases v <;> cases b <;> simp_all
    exact avoids (by simpa only [ea,eb] using present)
  exact ⟨a,b,hit first (by simp [missed]),hit second (by simp [missed]),hit third (by simp [missed])⟩

theorem five_edge_pattern_live (ab ac bc ad bd : Bool × Bool) :
    ∃ a b c d : Bool, (a = ab.1 ∨ b = ab.2) ∧ (a = ac.1 ∨ c = ac.2) ∧
      (b = bc.1 ∨ c = bc.2) ∧ (a = ad.1 ∨ d = ad.2) ∧ (b = bd.1 ∨ d = bd.2) := by
  obtain ⟨a,b,tab,tac,tad⟩ := three_sign_pairs ab (ac.1,bc.1) (ad.1,bd.1)
  have divide (k l : Bool × Bool) (any : a = k.1 ∨ b = l.1) :
      ∃ v : Bool, (a = k.1 ∨ v = k.2) ∧ (b = l.1 ∨ v = l.2) := by
    rcases any with left | right
    · exact ⟨l.2,.inl left,.inr rfl⟩
    · exact ⟨k.2,.inr rfl,.inl right⟩
  obtain ⟨c,lc,rc⟩ := divide ac bc tac
  obtain ⟨d,ld,rd⟩ := divide ad bd tad
  exact ⟨a,b,c,d,tab,lc,rc,ld,rd⟩

private theorem signed_on_name (r : Clause Nat) {v : Nat} (used : v ∈ support r) : ∃ b : Bool, (v,b) ∈ r := by
  obtain ⟨⟨u,b⟩,hl,same⟩ := support_mem.mp used
  obtain rfl : u = v := same
  exact ⟨b,hl⟩

private theorem edge_signs {f : Rows} (linear : Linear f) (x y : Nat) (apart : x ≠ y) :
    ∃ bits : Bool × Bool, ∀ r ∈ f, support r = {x,y} → (x,bits.1) ∈ r ∧ (y,bits.2) ∈ r := by
  classical
  by_cases existsRow : ∃ r ∈ f, support r = {x,y}
  · obtain ⟨r,hr,rs⟩ := existsRow
    obtain ⟨bx,onX⟩ := signed_on_name r (show x ∈ support r by simp [rs])
    obtain ⟨byY,onY⟩ := signed_on_name r (show y ∈ support r by simp [rs])
    refine ⟨(bx,byY),fun s hs ss => ?_⟩
    have same : r = s := by
      by_contra different
      have overlap := linear r hr s hs different
      rw [rs,ss,Finset.inter_self,Finset.card_pair apart] at overlap
      omega
    exact same ▸ ⟨onX,onY⟩
  · exact ⟨(false,false),fun r hr rs => (existsRow ⟨r,hr,rs⟩).elim⟩

private theorem pair_in_four {s : Finset Nat} {a b c d : Nat} (size : s.card = 2)
    (sub : s ⊆ {a,b,c,d}) (gap : s ≠ {c,d}) :
    s = {a,b} ∨ s = {a,c} ∨ s = {b,c} ∨ s = {a,d} ∨ s = {b,d} := by
  obtain ⟨x,y,distinct,rfl⟩ := Finset.card_eq_two.mp size
  have left : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa using sub (by simp : x ∈ ({x,y} : Finset Nat))
  have right : y = a ∨ y = b ∨ y = c ∨ y = d := by simpa using sub (by simp : y ∈ ({x,y} : Finset Nat))
  rcases left with rfl | rfl | rfl | rfl <;> rcases right with rfl | rfl | rfl | rfl <;>
    first | contradiction | (simp [Finset.pair_comm] at gap ⊢)

theorem missing_edge_sat {f : Rows} (linear : Linear f) (binary : ∀ r ∈ f, (support r).card = 2)
    {s missing : Finset Nat} (four : s.card = 4) (two : missing.card = 2) (subset : missing ⊆ s)
    (over : ∀ r ∈ f, support r ⊆ s) (absent : ∀ r ∈ f, support r ≠ missing) : Sat f := by
  obtain ⟨c,d,cd,rfl⟩ := Finset.card_eq_two.mp two
  have leftSize : (s \ {c,d}).card = 2 := by
    rw [Finset.card_sdiff_of_subset subset,four,Finset.card_pair cd]
  obtain ⟨a,b,ab,remainder⟩ := Finset.card_eq_two.mp leftSize
  have insideA : a ∈ s \ {c,d} := by rw [remainder]; simp
  have insideB : b ∈ s \ {c,d} := by rw [remainder]; simp
  have ac : a ≠ c := fun eq => (Finset.mem_sdiff.mp insideA).2 (by simp [eq])
  have ad : a ≠ d := fun eq => (Finset.mem_sdiff.mp insideA).2 (by simp [eq])
  have bc : b ≠ c := fun eq => (Finset.mem_sdiff.mp insideB).2 (by simp [eq])
  have bd : b ≠ d := fun eq => (Finset.mem_sdiff.mp insideB).2 (by simp [eq])
  have names : s = {a,b,c,d} := by
    have joined := Finset.sdiff_union_of_subset subset
    rw [remainder] at joined
    simpa only [Finset.insert_union,Finset.singleton_union] using joined.symm
  obtain ⟨eAB,oAB⟩ := edge_signs linear a b ab
  obtain ⟨eAC,oAC⟩ := edge_signs linear a c ac
  obtain ⟨eBC,oBC⟩ := edge_signs linear b c bc
  obtain ⟨eAD,oAD⟩ := edge_signs linear a d ad
  obtain ⟨eBD,oBD⟩ := edge_signs linear b d bd
  obtain ⟨va,vb,vc,vd,hAB,hAC,hBC,hAD,hBD⟩ := five_edge_pattern_live eAB eAC eBC eAD eBD
  let value (v : Nat) : Bool := if v = a then va else if v = b then vb else if v = c then vc else vd
  have valA : value a = va := by simp [value]
  have valB : value b = vb := by simp [value,ab.symm]
  have valC : value c = vc := by simp [value,ac.symm,bc.symm]
  have valD : value d = vd := by simp [value,ad.symm,bd.symm,cd.symm]
  refine ⟨value,fun r hr => ?_⟩
  have valid {x y : Nat} {first second : Bool} (hx : (x,first) ∈ r) (hy : (y,second) ∈ r)
      (ok : value x = first ∨ value y = second) : r.eval value = true :=
    (Clause.eval_eq_true_iff ..).mpr (ok.elim (fun on => ⟨(x,first),hx,on⟩) (fun on => ⟨(y,second),hy,on⟩))
  rcases pair_in_four (binary r hr) (names ▸ over r hr) (absent r hr) with eq | eq | eq | eq | eq
  · exact valid (oAB r hr eq).1 (oAB r hr eq).2 (valA.symm ▸ valB.symm ▸ hAB)
  · exact valid (oAC r hr eq).1 (oAC r hr eq).2 (valA.symm ▸ valC.symm ▸ hAC)
  · exact valid (oBC r hr eq).1 (oBC r hr eq).2 (valB.symm ▸ valC.symm ▸ hBC)
  · exact valid (oAD r hr eq).1 (oAD r hr eq).2 (valA.symm ▸ valD.symm ▸ hAD)
  · exact valid (oBD r hr eq).1 (oBD r hr eq).2 (valB.symm ▸ valD.symm ▸ hBD)

theorem at_most_five_sat {f : Rows} (linear : Linear f)
    (sizes : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3) (few : f.card ≤ 5) : Sat f := by
  classical
  by_contra unsat
  obtain ⟨t,within,smallBad,rows,names,noTriple⟩ := scarce_conflict linear sizes few unsat
  have binary (r : Clause Nat) (used : r ∈ t) : (support r).card = 2 := by
    obtain ⟨low,high⟩ := sizes r (within used)
    have off : (support r).card ≠ 3 := fun eq =>
      let present := Finset.mem_filter.mpr ⟨used,eq⟩
      (Finset.notMem_empty r) ((Finset.card_eq_zero.mp noTriple) ▸ present)
    omega
  let occupied := t.image support
  have occupies : occupied ⊆ (alphabet t).powersetCard 2 := by
    intro s used
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp used
    exact Finset.mem_powersetCard.mpr ⟨fun v hv => Finset.mem_biUnion.mpr ⟨r,hr,hv⟩,binary r hr⟩
  have room : ((alphabet t).powersetCard 2 \ occupied).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset occupies,Finset.card_powersetCard,names]
    have upper := (Finset.card_image_le (s := t) (f := support))
    change occupied.card ≤ t.card at upper
    rw [rows] at upper
    have six : (4 : Nat).choose 2 = 6 := by decide
    omega
  obtain ⟨p,whereAt⟩ := room
  obtain ⟨inPairs,outside⟩ := Finset.mem_sdiff.mp whereAt
  obtain ⟨sub,two⟩ := Finset.mem_powersetCard.mp inPairs
  exact smallBad (missing_edge_sat (fun r hr s hs => linear r (within hr) s (within hs)) binary names two sub
    (fun r hr v hv => Finset.mem_biUnion.mpr ⟨r,hr,hv⟩) (fun r hr eq => outside (Finset.mem_image.mpr ⟨r,hr,eq⟩)))

end CanonicalResidual.LinearTwoPinMinimum
