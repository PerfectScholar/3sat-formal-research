import ResidualSplitSigns

/-! Clause support identifies the origin of each row in the split construction. -/
namespace CanonicalResidual.SplitSigns

open Finset Cslib.Logic.PL GridBarrier Phase

theorem classify {f : Key} {row : Row} (hr : row ∈ split f) :
    row ∈ Grids.sourceRows f ∨
      (∃ r, row ∈ gridOf balancedShape r) ∨ row ∈ links f ∨ row ∈ guards f := by
  change row ∈ Separator.base f ∪ (links f ∪ guards f) at hr
  rcases Finset.mem_union.mp hr with base | extra
  · change row ∈ rename scale (Separator.seed f) ∪
      (vars (Separator.seed f)).biUnion (gridOf balancedShape) at base
    rcases Finset.mem_union.mp base with seed | tile
    · obtain ⟨r,hseed,eq⟩ := mem_rename.mp seed
      subst row
      change r ∈ rename Separator.offsetRoot f ∪ {Separator.seedRow} at hseed
      rcases Finset.mem_union.mp hseed with source | marker
      · exact Or.inl (mem_rename.mpr ⟨r,source,rfl⟩)
      · obtain rfl := Finset.mem_singleton.mp marker
        have root : 2 ∈ vars (Separator.seed f) :=
          Obligation.sourceRoots_seed f (Finset.mem_insert_self _ _)
        have tail : 18 ∈ vars (Separator.base f) := Obligation.cell_in_base f root 0
        exact Or.inr (Or.inr (Or.inl (mem_links.mpr ⟨true,0,18,tail,by decide,by decide,by decide⟩)))
    · obtain ⟨r,_,inTile⟩ := Finset.mem_biUnion.mp tile
      exact Or.inr (Or.inl ⟨r,inTile⟩)
  · exact Or.inr (Or.inr (Finset.mem_union.mp extra))

theorem source_included (f : Key) : Grids.sourceRows f ⊆ split f := by
  intro row listed
  obtain ⟨r,hr,rfl⟩ := mem_rename.mp listed
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rename.mpr
    ⟨r,Finset.mem_union_left _ hr,rfl⟩))

theorem names_map (e : Nat ↪ Nat) (c : Row) :
    Obligation.names (c.map (litMap e)) = (Obligation.names c).map e := by
  ext v
  constructor
  · intro h
    obtain ⟨s,ls⟩ := Obligation.mem_names.mp h
    obtain ⟨l,hl,equal⟩ := Finset.mem_map.mp ls
    exact Finset.mem_map.mpr ⟨l.1,Obligation.mem_names.mpr ⟨l.2,hl⟩,congrArg Prod.fst equal⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨s,ls⟩ := Obligation.mem_names.mp hw
    exact Obligation.mem_names.mpr ⟨s,(mem_mapped_lit e w s).mpr ls⟩

private theorem rename_unique {f : Key} (e : Nat ↪ Nat)
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    ∀ c ∈ rename e f, ∀ d ∈ rename e f, Obligation.names c = Obligation.names d → c = d := by
  intro r hr t ht scopes
  obtain ⟨c,hc,rfl⟩ := mem_rename.mp hr
  obtain ⟨d,hd,rfl⟩ := mem_rename.mp ht
  rw [names_map,names_map] at scopes
  rw [unique c hc d hd (Finset.map_inj.mp scopes)]

private theorem source_not_local {f : Key} {row : Row} (inSource : row ∈ Grids.sourceRows f)
    (width : ∀ r ∈ f, r.card = 3) (i : Nat) :
    ¬ ∀ l ∈ row, 9*i ≤ l.1 ∧ l.1 < 9*i+9 := by
  intro localScope
  have sub : row ⊆ ({(9*i,true),(9*i,false)} : Row) := by
    intro ⟨v,s⟩ used
    obtain ⟨r,e⟩ := Grids.source_literal inSource used
    have loc := localScope _ used
    change 9*i ≤ v ∧ v < 9*i+9 at loc
    change v = 9*(r+2) at e
    have eq : v = 9*i := by omega
    cases s <;> simp [eq]
  have upper := Finset.card_le_card sub
  have count : row.card = 3 := by
    obtain ⟨c,hc,rfl⟩ := mem_rename.mp inSource
    obtain ⟨d,hd,rfl⟩ := mem_rename.mp hc
    simpa using width d hd
  simp [count] at upper

private theorem source_far {f : Key} {row : Row} (hr : row ∈ Grids.sourceRows f) :
    ∀ v ∈ Obligation.names row, 18 ≤ v := by
  intro v hv
  obtain ⟨s,hs⟩ := Obligation.mem_names.mp hv
  obtain ⟨_,e⟩ := Grids.source_literal hr hs
  change v = _ at e
  omega

private theorem uniform_grid {row : Row} {r : Nat} (hr : row ∈ gridOf balancedShape r) :
    ∃ phase : Bool, ∀ l ∈ row, l.2 = phase := by
  obtain ⟨c,hc,rfl⟩ := mem_rename.mp hr
  have base : ∀ d ∈ balancedRows, ∃ s : Bool, ∀ l ∈ d, l.2 = s := by decide
  obtain ⟨s,same⟩ := base c hc
  refine ⟨s,?_⟩
  intro l hl
  obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hl
  exact same m hm

private theorem names_bus (s : Bool) (i : Fin 3) (v : Nat) :
    Obligation.names (busRow (lo s i) (hi s i) v s) = {lo s i,hi s i,v} := by
  simp [Obligation.names,busRow]

private theorem names_guard (a r : Nat) :
    Obligation.names (Obligation.guard a r) = {a,shift r 4,shift r 5} := by
  simp [Obligation.names,Obligation.guard]

private theorem lo_ne (s : Bool) (i : Fin 3) : lo s i ≠ hi s i := by simp [hi]

private theorem link_names_unique {s t : Bool} {i j : Fin 3} {v w : Nat}
    (v0 : v ≠ lo s i) (v1 : v ≠ hi s i)
    (same : Obligation.names (busRow (lo s i) (hi s i) v s) =
      Obligation.names (busRow (lo t j) (hi t j) w t)) :
    busRow (lo s i) (hi s i) v s = busRow (lo t j) (hi t j) w t := by
  rw [names_bus,names_bus] at same
  have left : lo s i = lo t j ∨ lo s i = hi t j ∨ lo s i = w := by
    have inside : lo s i ∈ ({lo t j,hi t j,w} : Finset Nat) := same ▸ (Finset.mem_insert_self _ _)
    simpa using inside
  have right : hi s i = lo t j ∨ hi s i = hi t j ∨ hi s i = w := by
    have inside : hi s i ∈ ({lo t j,hi t j,w} : Finset Nat) := same ▸ (by simp)
    simpa using inside
  have hit : (lo s i = lo t j ∨ lo s i = hi t j) ∨
      (hi s i = lo t j ∨ hi s i = hi t j) := by
    by_contra miss
    push Not at miss
    have a := left.resolve_left miss.1.1
    have b := right.resolve_left miss.2.1
    exact lo_ne s i ((a.resolve_left miss.1.2).trans (b.resolve_left miss.2.2).symm)
  have one : ∀ b c (k l : Fin 3), ((lo b k = lo c l ∨ lo b k = hi c l) ∨
      (hi b k = lo c l ∨ hi b k = hi c l)) → b = c ∧ k = l := by decide
  obtain ⟨rfl,rfl⟩ := one s t i j hit
  have tail : v = lo s i ∨ v = hi s i ∨ v = w := by
    have inside : v ∈ ({lo s i,hi s i,w} : Finset Nat) := same ▸ (by simp)
    simpa using inside
  rw [tail.resolve_left v0 |>.resolve_left v1]

private theorem guards_names_unique {a b r t : Nat} (an : a ∈ endpoints) (bn : b ∈ endpoints)
    (r2 : 2 ≤ r) (t2 : 2 ≤ t)
    (same : Obligation.names (Obligation.guard a r) = Obligation.names (Obligation.guard b t)) :
    Obligation.guard a r = Obligation.guard b t := by
  rw [names_guard,names_guard] at same
  have aSmall := end_small a an
  have bSmall := end_small b bn
  have left : a = b ∨ a = shift t 4 ∨ a = shift t 5 := by
    have inside : a ∈ ({b,shift t 4,shift t 5} : Finset Nat) := same ▸ (Finset.mem_insert_self _ _)
    simpa using inside
  have right : shift r 4 = b ∨ shift r 4 = shift t 4 ∨ shift r 4 = shift t 5 := by
    have inside : shift r 4 ∈ ({b,shift t 4,shift t 5} : Finset Nat) := same ▸ (by simp)
    simpa using inside
  have ab : a = b := by
    change a = b ∨ a = 9*t+4 ∨ a = 9*t+5 at left
    omega
  have rt : r = t := by
    change 9*r+4 = b ∨ 9*r+4 = 9*t+4 ∨ 9*r+4 = 9*t+5 at right
    omega
  rw [ab,rt]

private theorem link_guard_distinct {s : Bool} {i : Fin 3} {v a r : Nat} (far : 2 ≤ r) :
    Obligation.names (busRow (lo s i) (hi s i) v s) ≠ Obligation.names (Obligation.guard a r) := by
  rw [names_bus,names_guard]
  intro equal
  have low : lo s i = a ∨ lo s i = shift r 4 ∨ lo s i = shift r 5 := by
    have seen : lo s i ∈ ({a,shift r 4,shift r 5} : Finset Nat) := equal ▸ (Finset.mem_insert_self _ _)
    simpa using seen
  have high : hi s i = a ∨ hi s i = shift r 4 ∨ hi s i = shift r 5 := by
    have seen : hi s i ∈ ({a,shift r 4,shift r 5} : Finset Nat) := equal ▸ (by simp)
    simpa using seen
  have lower := lo_small s i
  have upper := hi_small s i
  change lo s i = a ∨ lo s i = 9*r+4 ∨ lo s i = 9*r+5 at low
  change hi s i = a ∨ hi s i = 9*r+4 ∨ hi s i = 9*r+5 at high
  exact lo_ne s i (by omega)

theorem twin_empty (f : Key) (width : ∀ r ∈ f, r.card = 3)
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    Twin.bodies (split f) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro body found
  obtain ⟨c,hc,l,hl,partner,_⟩ := Twin.mem_bodies.mp found
  let d := Twin.mate c l
  have same : Obligation.names d = Obligation.names c := Twin.mate_names hl
  have unequal : d ≠ c := Twin.mate_diff hl
  have sourceUnique := rename_unique scale (rename_unique Separator.offsetRoot unique)
  have local_companion {r : Nat} {p q : Row} (equal : Obligation.names p = Obligation.names q)
      (origin : p ∈ gridOf balancedShape r) : ∀ z ∈ q, 9*r ≤ z.1 ∧ z.1 < 9*r+9 := by
    intro z hz
    have used : z.1 ∈ Obligation.names q := Obligation.mem_names.mpr ⟨z.2,hz⟩
    obtain ⟨b,old⟩ := Obligation.mem_names.mp (equal.symm ▸ used)
    exact (grid_row_info origin).2 (z.1,b) old
  have nonGrid {r : Nat} {p : Row} (inBlock : ∀ z ∈ p, 9*r ≤ z.1 ∧ z.1 < 9*r+9)
      (other : p ∈ Grids.sourceRows f ∨ p ∈ links f ∨ p ∈ guards f) : False := by
    rcases other with source | link | guard
    · exact source_not_local source width r inBlock
    · exact spans (Finset.mem_union_left _ link) r inBlock
    · exact spans (Finset.mem_union_right _ guard) r inBlock
  have different_source {p q : Row} (source : p ∈ Grids.sourceRows f)
      (extra : q ∈ links f ∨ q ∈ guards f) (eq : Obligation.names p = Obligation.names q) : False := by
    have near : ∃ v ∈ Obligation.names q, v < 18 := by
      rcases extra with link | guard
      · obtain ⟨s,i,w,_,_,_,rfl⟩ := mem_links.mp link
        exact ⟨lo s i,by simp [names_bus],(lo_small s i).trans (by decide)⟩
      · obtain ⟨a,ha,r,_,rfl⟩ := mem_guards.mp guard
        exact ⟨a,by simp [names_guard],end_small a ha⟩
    obtain ⟨v,used,small⟩ := near
    exact (not_le_of_gt small) (source_far source v (eq.symm ▸ used))
  rcases classify hc with source | ⟨r,tile⟩ | link | guard
  · rcases classify partner with src | ⟨r,tile⟩ | lk | gd
    · exact unequal (sourceUnique d src c source same)
    · exact source_not_local source width r (local_companion same tile)
    · exact different_source source (Or.inl lk) same.symm
    · exact different_source source (Or.inr gd) same.symm
  · rcases classify partner with src | ⟨t,otherTile⟩ | lk | gd
    · exact nonGrid (local_companion same.symm tile) (Or.inl src)
    · obtain ⟨s,uniform⟩ := uniform_grid tile
      obtain ⟨b,all⟩ := uniform_grid otherTile
      have count := widths f width c hc
      have remains : (c.erase l).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hl,count]; decide)
      obtain ⟨w,hw⟩ := remains
      have sameSign := (uniform l hl).trans (uniform w (Finset.mem_erase.mp hw).2).symm
      have foundOpp := all (Twin.opposite l) (by simp [Twin.mate])
      have foundSame := all w (by exact Finset.mem_insert_of_mem hw)
      have conflict : (!l.2) = l.2 := foundOpp.trans (foundSame.symm.trans sameSign.symm)
      cases h : l.2 <;> simp [h] at conflict
    · exact nonGrid (local_companion same.symm tile) (Or.inr (Or.inl lk))
    · exact nonGrid (local_companion same.symm tile) (Or.inr (Or.inr gd))
  · rcases classify partner with src | ⟨r,tile⟩ | lk | gd
    · exact different_source src (Or.inl link) same
    · exact nonGrid (local_companion same tile) (Or.inr (Or.inl link))
    · obtain ⟨s,i,v,_,_,_,rfl⟩ := mem_links.mp link
      obtain ⟨t,j,w,_,wa,wb,eq⟩ := mem_links.mp lk
      change busRow (lo t j) (hi t j) w t = d at eq
      rw [← eq] at same
      exact unequal (eq.symm.trans (link_names_unique wa wb same))
    · obtain ⟨s,i,v,_,_,_,rfl⟩ := mem_links.mp link
      obtain ⟨a,_,r,hr,eq⟩ := mem_guards.mp gd
      change Obligation.guard a r = d at eq
      rw [← eq] at same
      exact link_guard_distinct (Obligation.sourceRoots_ge hr) same.symm
  · rcases classify partner with src | ⟨r,tile⟩ | lk | gd
    · exact different_source src (Or.inr guard) same
    · exact nonGrid (local_companion same tile) (Or.inr (Or.inr guard))
    · obtain ⟨a,_,r,hr,rfl⟩ := mem_guards.mp guard
      obtain ⟨s,i,v,_,_,_,eq⟩ := mem_links.mp lk
      change busRow (lo s i) (hi s i) v s = d at eq
      rw [← eq] at same
      exact link_guard_distinct (Obligation.sourceRoots_ge hr) same
    · obtain ⟨a,ha,r,hr,rfl⟩ := mem_guards.mp guard
      obtain ⟨b,hb,t,ht,eq⟩ := mem_guards.mp gd
      change Obligation.guard b t = d at eq
      rw [← eq] at same
      exact unequal (eq.symm.trans (guards_names_unique hb ha
        (Obligation.sourceRoots_ge ht) (Obligation.sourceRoots_ge hr) same))

theorem fold_fixed (f : Key) (width : ∀ r ∈ f, r.card = 3)
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    Twin.fold (split f) = split f := by
  rw [Twin.fold,twin_empty f width unique,Finset.union_empty]
  apply Finset.filter_true_of_mem
  intro r hr
  rintro ⟨d,hd,strict⟩
  have lt := Finset.card_lt_card strict
  rw [widths f width _ hr,widths f width _ hd] at lt
  omega

theorem pair_fixed (f : Key) (width : ∀ r ∈ f, r.card = 3)
    (unique : ∀ c ∈ f, ∀ d ∈ f, Obligation.names c = Obligation.names d → c = d) :
    Paired.edges (split f) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ found
  have count := large f
  have body := Paired.edge_in_bodies (by omega) found
  rw [twin_empty f width unique] at body
  exact Finset.notMem_empty _ body

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.twin_empty
#print axioms CanonicalResidual.SplitSigns.pair_fixed
