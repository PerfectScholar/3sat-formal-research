import ResidualColourTerminalPaddingErase

namespace CanonicalResidual.ColourApexFold.TerminalPadding

open Erase (twinClass sameOpen inspect erase check kept outsideNeighbours)
open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)

private theorem name_not_in_hubs (x : Nat) : name x ∉ hubs := by
  intro used
  have h := mem_hubs.mp used
  unfold name at h
  omega

private theorem cell_not_in_hubs {c x : Nat} (cell : c ∈ cells x) : c ∉ hubs := by
  intro used
  have h := mem_hubs.mp used
  have large := (mem_cells.mp cell).1
  unfold name at large
  omega

theorem pad_hub_neighbours {g : Graph} {h v : Nat} (hub : h ∈ hubs) :
    adjacent (pad g) h v = true ↔ v ∈ bank g := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with before | after
    · rcases padded_edges.mp before with old | ⟨bankH,_⟩ | ⟨x,_,rfl,_⟩
      · obtain ⟨x,_,_,rfl,_⟩ := mem_relabel_edges.mp old
        exact (name_not_in_hubs x hub).elim
      · exact (bank_not_hub bankH hub).elim
      · exact (name_not_in_hubs x hub).elim
    · rcases padded_edges.mp after with old | ⟨live,_⟩ | ⟨_,_,_,cell⟩
      · obtain ⟨_,x,_,_,rfl⟩ := mem_relabel_edges.mp old
        exact (name_not_in_hubs x hub).elim
      · exact live
      · exact (cell_not_in_hubs cell hub).elim
  · intro cell
    exact (adjacent_symm _ _ _).trans (bank_hub_joins cell hub)

theorem pad_bank_independent {g : Graph} {x y : Nat} (first : x ∈ bank g) (last : y ∈ bank g) :
    adjacent (pad g) x y = false := by
  have empty {u v : Nat} (bu : u ∈ bank g) (bv : v ∈ bank g) : (u,v) ∉ (pad g).2 := by
    intro edge
    rcases padded_edges.mp edge with old | ⟨_,hub⟩ | ⟨w,_,rfl,_⟩
    · obtain ⟨w,_,_,rfl,_⟩ := mem_relabel_edges.mp old
      exact name_not_bank g w bu
    · exact bank_not_hub bv hub
    · exact name_not_bank g w bu
  exact Bool.eq_false_iff.mpr (fun edge => (adjacent_iff.mp edge).elim (empty first last) (empty last first))

theorem pad_bank_to_old {g : Graph} {c x : Nat} (cell : c ∈ bank g)
    (edge : adjacent (pad g) c (name x) = true) : c ∈ cells x := by
  rcases adjacent_iff.mp edge with ahead | back
  · rcases padded_edges.mp ahead with old | ⟨_,hub⟩ | ⟨v,_,rfl,_⟩
    · obtain ⟨v,_,_,rfl,_⟩ := mem_relabel_edges.mp old
      exact (name_not_bank g v cell).elim
    · exact (name_not_in_hubs x hub).elim
    · exact (name_not_bank g v cell).elim
  · rcases padded_edges.mp back with old | ⟨inBank,_⟩ | ⟨y,_,same,live⟩
    · obtain ⟨_,v,_,_,rfl⟩ := mem_relabel_edges.mp old
      exact (name_not_bank g v cell).elim
    · exact (name_not_bank g x inBank).elim
    · exact name_injective same ▸ live

theorem inspect_bank_mem {g : Graph} {h v : Nat} (hub : h ∈ hubs) :
    v ∈ (inspect (pad g,h)).2.2 ↔ v ∈ bank g := by
  constructor
  · intro hv
    exact (pad_hub_neighbours hub).mp (mem_neighbourhood.mp hv).2
  · intro hv
    exact mem_neighbourhood.mpr ⟨padded_vertices.mpr (.inr (.inl hv)),(pad_hub_neighbours hub).mpr hv⟩

theorem inspect_hub_mem {g : Graph} {h v : Nat} (hub : h ∈ hubs) :
    v ∈ (inspect (pad g,h)).2.1 ↔ v ∈ hubs := by
  constructor
  · intro used
    obtain ⟨live,equal⟩ := Erase.twin_mem.mp used
    rcases padded_vertices.mp live with already | cell | old
    · exact already
    · have dummy : 3 ∈ bank g := mem_bank.mpr (.inl (by decide))
      have atH := (pad_hub_neighbours hub).mpr dummy
      have atV := pad_bank_independent cell dummy
      have eq := equal 3 (padded_vertices.mpr (.inr (.inl dummy)))
      exact (Bool.false_ne_true (atV.symm.trans (eq.trans atH))).elim
    · obtain ⟨x,_,rfl⟩ := mem_old_names.mp old
      have dummy : 3 ∈ bank g := mem_bank.mpr (.inl (by decide))
      have atH := (pad_hub_neighbours hub).mpr dummy
      have atV := (equal 3 (padded_vertices.mpr (.inr (.inl dummy)))).trans atH
      have cell := pad_bank_to_old dummy ((adjacent_symm _ _ _).trans atV)
      have bounds := (mem_cells.mp cell).1
      unfold name at bounds
      omega
  · intro yes
    refine Erase.twin_mem.mpr ⟨padded_vertices.mpr (.inl yes),fun x _ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    exact (pad_hub_neighbours yes).trans (pad_hub_neighbours hub).symm

theorem kept_padding {g : Graph} {h v : Nat} (hub : h ∈ hubs) :
    kept (inspect (pad g,h)) v = true ↔ v ∉ hubs ∧ v ∉ bank g := by
  rw [Erase.kept_iff,inspect_hub_mem hub,inspect_bank_mem hub]

private theorem kept_live_is_old {g : Graph} {h v : Nat} (hub : h ∈ hubs)
    (live : v ∈ (pad g).1) (survives : kept (inspect (pad g,h)) v = true) : v ∈ oldNames g := by
  obtain ⟨notHub,notBank⟩ := (kept_padding hub).mp survives
  exact ((padded_vertices.mp live).resolve_left notHub).resolve_left notBank

private theorem outside_uses_owner {g : Graph} {h c v : Nat} (hub : h ∈ hubs) (cell : c ∈ bank g)
    (used : v ∈ outsideNeighbours (inspect (pad g,h)) c) : ∃ x,v = name x ∧ c ∈ cells x := by
  obtain ⟨live,keep⟩ := List.mem_filter.mp used
  obtain ⟨active,edge⟩ := mem_neighbourhood.mp live
  obtain ⟨x,_,rfl⟩ := mem_old_names.mp (kept_live_is_old hub active keep)
  exact ⟨x,rfl,pad_bank_to_old cell edge⟩

private theorem nodup_one {xs : List Nat} (distinct : xs.Nodup) (unique : ∀ a ∈ xs,∀ b ∈ xs,a = b) :
    xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons v rest =>
    cases rest with
    | nil => simp
    | cons w someMore =>
      have near := unique v List.mem_cons_self w (List.mem_cons_of_mem _ List.mem_cons_self)
      subst w
      exact ((List.nodup_cons.mp distinct).1 List.mem_cons_self).elim

theorem check_padding {g : Graph} {h : Nat} (hub : h ∈ hubs) : check (inspect (pad g,h)) = true := by
  let p := inspect (pad g,h)
  apply List.all_eq_true.mpr
  intro c used
  have real := (inspect_bank_mem hub).mp used
  have a : (!p.2.1.contains c) = true := by
    simpa using (show c ∉ p.2.1 from fun h => bank_not_hub real ((inspect_hub_mem hub).mp h))
  have b : p.2.2.all (fun d => !adjacent (pad g) c d) = true := by
    apply List.all_eq_true.mpr
    intro d usedD
    simp [pad_bank_independent real ((inspect_bank_mem hub).mp usedD)]
  have nd : (outsideNeighbours p c).Nodup := ((List.nodup_dedup _)).filter _
  have size : (outsideNeighbours p c).length ≤ 1 := by
    apply nodup_one nd
    intro a ha b hb
    obtain ⟨x,rfl,xOwn⟩ := outside_uses_owner hub real ha
    obtain ⟨y,rfl,yOwn⟩ := outside_uses_owner hub real hb
    exact congrArg name (cell_owner xOwn yOwn)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,decide_eq_true size⟩

private theorem padding_exterior_names {g : Graph} {h : Nat} (hub : h ∈ hubs) :
    ((pad g).1.filter (kept (inspect (pad g,h)))) = oldNames g := by
  have noHub : hubs.filter (kept (inspect (pad g,h))) = [] :=
    List.filter_eq_nil_iff.mpr (fun x used yes => ((kept_padding hub).mp yes).1 used)
  have noBank : (bank g).filter (kept (inspect (pad g,h))) = [] :=
    List.filter_eq_nil_iff.mpr (fun x used yes => ((kept_padding hub).mp yes).2 used)
  have allOld : (oldNames g).filter (kept (inspect (pad g,h))) = oldNames g :=
    List.filter_eq_self.mpr (fun x used => (kept_padding hub).mpr ⟨old_not_hub used,old_not_bank used⟩)
  change ((hubs ++ bank g ++ oldNames g).filter (kept (inspect (pad g,h)))) = _
  rw [List.filter_append,List.filter_append,noHub,noBank,allOld]
  rfl

theorem erase_padding {g : Graph} {h : Nat} (scope : PairQuotient.ScopedEdges g) (hub : h ∈ hubs) :
    erase (inspect (pad g,h)) = renamed g := by
  change induce (pad g) ((pad g).1.filter (kept (inspect (pad g,h)))) = renamed g
  rw [padding_exterior_names (g := g) hub]
  let inOld := fun (e : Edge) => (oldNames g).contains e.1 && (oldNames g).contains e.2
  have keepOld : (oldEdges g).filter inOld = oldEdges g := by
    apply List.filter_eq_self.mpr
    intro e used
    obtain ⟨x,y⟩ := e
    obtain ⟨a,b,edge,left,right⟩ := mem_relabel_edges.mp used
    subst x
    subst y
    obtain ⟨ha,hb⟩ := scope (a,b) edge
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (mem_old_names.mpr ⟨a,ha,rfl⟩),
      List.contains_iff_mem.mpr (mem_old_names.mpr ⟨b,hb,rfl⟩)⟩
  have dropBank : (bankEdges g).filter inOld = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e used hit
    have eBank := (mem_bank_edges.mp used).1
    have eOld := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).1
    exact old_not_bank eOld eBank
  have dropAttach : (attachEdges g).filter inOld = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e used hit
    obtain ⟨v,live,_,cell⟩ := mem_attach_edges.mp used
    exact old_not_bank (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).2) (cell_in_bank live cell)
  change (oldNames g,(oldEdges g ++ bankEdges g ++ attachEdges g).filter inOld) = _
  rw [List.filter_append,List.filter_append,keepOld,dropBank,dropAttach]
  simp [renamed]

theorem scan_pad_recovers {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    Erase.scan (pad g) = some (renamed g) := by
  have yes : Erase.attempt (pad g,0) = some (renamed g) := by
    simp [Erase.attempt,check_padding (g := g) (h := 0) (by decide),erase_padding scope (h := 0) (by decide)]
  change (0::1::2::(bank g ++ oldNames g)).findSome? (fun h => Erase.attempt (pad g,h)) = _
  simp [yes]

theorem renamed_adjacency (g : Graph) (x y : Nat) :
    adjacent (renamed g) (name x) (name y) = adjacent g x y := by
  apply Bool.eq_iff_iff.mpr
  rw [adjacent_iff,adjacent_iff]
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨a,b,used,ha,hb⟩ := mem_relabel_edges.mp h
      exact .inl ((name_injective ha) ▸ (name_injective hb) ▸ used)
    · obtain ⟨a,b,used,ha,hb⟩ := mem_relabel_edges.mp h
      exact .inr ((name_injective ha) ▸ (name_injective hb) ▸ used)
  · rintro (h | h)
    · exact .inl (mem_relabel_edges.mpr ⟨x,y,h,rfl,rfl⟩)
    · exact .inr (mem_relabel_edges.mpr ⟨y,x,h,rfl,rfl⟩)

theorem renamed_exact (g : Graph) : Colourable (renamed g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨f,fit⟩
    refine ⟨f ∘ name,fun x hx y hy edge => ?_⟩
    exact fit _ (mem_old_names.mpr ⟨x,hx,rfl⟩) _ (mem_old_names.mpr ⟨y,hy,rfl⟩)
      ((renamed_adjacency g x y).trans edge)
  · rintro ⟨f,fit⟩
    let paint (v : Nat) := f ((v-6)/4)
    have read (x : Nat) : paint (name x) = f x := by
      change f ((name x-6)/4) = f x
      congr 1
      unfold name
      omega
    refine ⟨paint,fun a ha b hb edge => ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_old_names.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_old_names.mp hb
    rw [read,read]
    exact fit x hx y hy ((renamed_adjacency g x y).symm.trans edge)

theorem pad_exact {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    Colourable (pad g) 3 ↔ Colourable g 3 :=
  ((Erase.scan_exact (scan_pad_recovers scope)).symm).trans (renamed_exact g)

private theorem flat_cells_nodup {xs : List Nat} (unique : xs.Nodup) : (xs.flatMap cells).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨by simp [cells],ih nd,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨b,hb,byCell⟩ := List.mem_flatMap.mp hy
    exact outside (cell_owner hx byCell ▸ hb)

theorem pad_nodup {g : Graph} (unique : g.1.Nodup) : (pad g).1.Nodup := by
  have bankNd : (bank g).Nodup := by
    refine List.nodup_append.mpr ⟨by decide,flat_cells_nodup unique,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨x,_,cell⟩ := List.mem_flatMap.mp hb
    have low := (mem_spare.mp ha).2
    have high := (mem_cells.mp cell).1
    unfold name at high
    omega
  change (hubs ++ bank g ++ oldNames g).Nodup
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by decide,bankNd,?_⟩,
    List.Nodup.map name_injective unique,?_⟩
  · intro h hHub c cBank eq
    subst h
    exact bank_not_hub cBank hHub
  · intro v endSet old oldUsed eq
    subst old
    exact (List.mem_append.mp endSet).elim (old_not_hub oldUsed) (old_not_bank oldUsed)

private theorem flat_size {α β : Type} (f : α → List β) {k : Nat} (fixed : ∀ x,(f x).length = k)
    (xs : List α) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,fixed,ih,Nat.succ_mul]
    omega

theorem vertex_count (g : Graph) : (pad g).1.length = 4*g.1.length+6 := by
  have size := flat_size cells (k := 3) (fun x => by simp [cells]) g.1
  simp [pad,bank,oldNames,hubs,spare,size]
  omega

theorem edge_count (g : Graph) : (pad g).2.length = g.2.length+12*g.1.length+9 := by
  have cellsLen := flat_size cells (k := 3) (fun x => by simp [cells]) g.1
  have hubLen := flat_size (fun v : Nat => hubs.map (v,·)) (k := 3) (fun _ => by simp [hubs]) (bank g)
  have attend := flat_size (fun v : Nat => (cells v).map (name v,·)) (k := 3)
    (fun x => by simp [cells]) g.1
  have b : (bankEdges g).length = (bank g).length*3 := hubLen
  have a : (attachEdges g).length = g.1.length*3 := attend
  change (oldEdges g ++ bankEdges g ++ attachEdges g).length = _
  rw [List.length_append,List.length_append,a,b]
  simp [oldEdges,bank,spare,cellsLen]
  omega

end CanonicalResidual.ColourApexFold.TerminalPadding
