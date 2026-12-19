import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSummaryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open SignedSharing (Form Triple Source rowHolds)

abbrev Located := Query × Ports.Ends

def coreName (n : Nat) : Nat := 2*n+4

def leafName (n : Nat) : Nat := 2*n+5

theorem coreName_injective : Function.Injective coreName := by
  intro x y h
  unfold coreName at h
  omega

def spoke (n : Nat) : Triple := (coreName n,0,leafName n)

def exteriorRow : Triple := (1,2,3)

def localRows (q : Query) : Form :=
  q.1.map (Pivot.rename coreName) ++ (Ports.Closure.keys q).map spoke

def place (q : Query) : Located :=
  ((localRows q ++ [exteriorRow],1,2),(coreName q.2.1,coreName q.2.2))

def regionQuery (p : Located) : Query :=
  (Ports.body p.1.1 (Ports.Bundle.gathered p.1 p.2),p.2)

def HasSingleRegion (p : Located) : Prop :=
  p.2.1 ≠ p.2.2 ∧
    ∃ inside ∈ Ports.Bundle.withinPins p.1 p.2,
      ∀ other ∈ Ports.Bundle.withinPins p.1 p.2, other = inside

private theorem rename_row (a : Nat → Bool) (row : Triple) :
    rowHolds (Pivot.rename coreName row) a ↔ rowHolds row (a ∘ coreName) := Iff.rfl

theorem local_exact (q : Query) : Pinned (localRows q,(place q).2) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,left,right⟩
    refine ⟨a ∘ coreName,fun r hr => (rename_row a r).mp ?_,left,right⟩
    exact model _ (List.mem_append_left _ (List.mem_map_of_mem hr))
  · rintro ⟨a,model,left,right⟩
    let value (n : Nat) := a ((n-4)/2)
    have core (n : Nat) : value (coreName n) = a n := by
      change a ((2*n+4-4)/2) = a n
      congr 1
      omega
    have leaf (n : Nat) : value (leafName n) = a n := by
      change a ((2*n+5-4)/2) = a n
      congr 1
      omega
    have same : value ∘ coreName = a := funext core
    refine ⟨value,?_,(core _).trans left,(core _).trans right⟩
    intro r used
    rcases List.mem_append.mp used with hit | hit
    · obtain ⟨t,known,rfl⟩ := List.mem_map.mp hit
      exact (rename_row value t).mpr (same.symm ▸ model t known)
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hit
      exact .inr ((core n).trans (leaf n).symm)

private theorem key_of_name {q : Query} {n : Nat} (live : n ∈ Pivot.names q.1) :
    n ∈ Ports.Closure.keys q :=
  List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ live))

private theorem core_low (n : Nat) : 4 ≤ coreName n := by unfold coreName; omega

private theorem leaf_low (n : Nat) : 4 ≤ leafName n := by unfold leafName; omega

private theorem local_names {q : Query} {r : Triple} (hr : r ∈ localRows q) {x : Nat} (hx : x ∈ Names r) :
    x = 0 ∨ ∃ n ∈ Ports.Closure.keys q, x = coreName n ∨ x = leafName n := by
  rcases List.mem_append.mp hr with base | added
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp base
    rw [names_rename] at hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨n,key_of_name (List.mem_flatMap.mpr ⟨t,ht,hn⟩),.inl rfl⟩
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp added
    simp only [spoke,Names,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .inr ⟨n,hn,.inl rfl⟩
    · exact .inl rfl
    · exact .inr ⟨n,hn,.inr rfl⟩

private theorem local_name_range {q : Query} {r : Triple} (hr : r ∈ localRows q) {x : Nat} (hx : x ∈ Names r) :
    x = 0 ∨ 4 ≤ x := by
  rcases local_names hr hx with h | ⟨n,_,rfl | rfl⟩
  · exact .inl h
  · exact .inr (core_low n)
  · exact .inr (leaf_low n)

theorem place_ambient_pinned (q : Query) : Pinned (place q).1 := by
  let a (x : Nat) : Bool := (x == 1) || (x == 3)
  refine ⟨a,?_,rfl,rfl⟩
  intro r used
  rcases List.mem_append.mp used with inside | outside
  · apply (Ports.row_congr (b := fun _ => false) ?_).mpr (.inl rfl)
    intro x hx
    have range := local_name_range inside hx
    have notFirst : x ≠ 1 := by rcases range with h | h <;> omega
    have notLast : x ≠ 3 := by rcases range with h | h <;> omega
    simp [a,notFirst,notLast]
  · obtain rfl := List.mem_singleton.mp outside
    exact .inr rfl

theorem localRows_count (q : Query) :
    (localRows q).length = q.1.length + (Ports.Closure.keys q).length := by
  simp [localRows]

private def interior (q : Query) (x : Nat) : Prop :=
  (x = 0 ∨ 4 ≤ x) ∧ x ≠ (place q).2.1 ∧ x ≠ (place q).2.2

private theorem separated (q : Query) : IsolatedNames (place q).1 (place q).2 (interior q) := by
  refine ⟨fun _ h => h.2,?_,?_⟩
  · intro x hx
    change x ≠ 1 ∧ x ≠ 2
    rcases hx.1 with zero | low <;> omega
  · intro r listed x hx hi y hy
    have inRegion : r ∈ localRows q := by
      rcases List.mem_append.mp listed with h | h
      · exact h
      · obtain rfl := List.mem_singleton.mp h
        simp only [exteriorRow,Names,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hi.1 with h | h <;> omega
    by_cases left : y = (place q).2.1
    · exact .inr (.inl left)
    by_cases right : y = (place q).2.2
    · exact .inr (.inr right)
    exact .inl ⟨local_name_range inRegion hy,left,right⟩

private theorem third_name {r : Triple} (shape : (Names r).Nodup) (p : Ports.Ends) :
    ∃ x ∈ Names r, x ≠ p.1 ∧ x ≠ p.2 := by
  obtain ⟨x,y,z⟩ := r
  by_contra! all
  have only (n : Nat) (live : n ∈ Names (x,y,z)) : n = p.1 ∨ n = p.2 := by
    by_cases left : n = p.1
    · exact .inl left
    · exact .inr (all n live left)
  have a := only x (by simp [Names,Pivot.rowNames])
  have b := only y (by simp [Names,Pivot.rowNames])
  have c := only z (by simp [Names,Pivot.rowNames])
  simp only [Names,Pivot.rowNames,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or] at shape
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> omega

theorem scoped_rows_exact (q : Query) (shape : ∀ r ∈ q.1, (Names r).Nodup) :
    (regionQuery (place q)).1 = localRows q := by
  let inside := Ports.Bundle.gathered (place q).1 (place q).2
  have every (r : Triple) (used : r ∈ localRows q) : Ports.touches inside r = true := by
    have seen : ∃ x ∈ Names r, interior q x := by
      rcases List.mem_append.mp used with base | added
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp base
        obtain ⟨n,hn,off₁,off₂⟩ := third_name (shape t ht) q.2
        refine ⟨coreName n,?_,.inr (core_low n),fun h => off₁ (coreName_injective h),
          fun h => off₂ (coreName_injective h)⟩
        rw [names_rename]
        exact List.mem_map_of_mem hn
      · obtain ⟨n,_,rfl⟩ := List.mem_map.mp added
        refine ⟨0,by simp [Names,Pivot.rowNames,spoke],.inl rfl,?_,?_⟩
        · have low := core_low q.2.1
          change 0 ≠ coreName q.2.1
          omega
        · have low := core_low q.2.2
          change 0 ≠ coreName q.2.2
          omega
    obtain ⟨x,hx,h⟩ := seen
    exact (Ports.touches_exact ..).mpr ⟨x,hx,gathered_contains_isolated (separated q) h
      (List.mem_flatMap.mpr ⟨r,List.mem_append_left _ used,hx⟩)⟩
  have checked := (Ports.checkRegion_exact ..).mp (Ports.Bundle.gathered_check (place q).1 (place q).2)
  have outside : Ports.touches inside exteriorRow = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have ext : exteriorRow ∈ Ports.body (place q).1.1 inside :=
      List.mem_filter.mpr ⟨List.mem_append_right _ (by simp),hit⟩
    have left := checked.2.2.2.2 exteriorRow ext 1 (by simp [exteriorRow,Pivot.rowNames])
    have lo := core_low q.2.1
    have hi := core_low q.2.2
    change 1 ∈ inside ∨ 1 = coreName q.2.1 ∨ 1 = coreName q.2.2 at left
    rcases left with pinned | bad | bad
    · exact checked.2.2.1 pinned
    · omega
    · omega
  change ((localRows q ++ [exteriorRow]).filter (Ports.touches inside)) = localRows q
  rw [List.filter_append,List.filter_eq_self.mpr every]
  simp [outside]

private theorem all_parts_have_hub (q : Query) {inside : Ports.Names}
    (active : inside ∈ Ports.Bundle.withinPins (place q).1 (place q).2) : 0 ∈ inside := by
  obtain ⟨part,first,_⟩ := Ports.Bundle.withinPins_exact.mp active
  have closed := Ports.parts_closed part
  have zero (r : Triple) (listed : r ∈ (place q).1.1)
      (touch : Ports.touches inside r = true) (hit : 0 ∈ Names r) : 0 ∈ inside := by
    have h := closed r (List.mem_filter.mpr ⟨listed,touch⟩) 0 hit
    change 0 ∈ inside ∨ 0 = coreName q.2.1 ∨ 0 = coreName q.2.2 at h
    have left := core_low q.2.1
    have right := core_low q.2.2
    rcases h with pin | pin | pin
    · exact pin
    · omega
    · omega
  obtain ⟨seed,available,same⟩ := Ports.parts_exact.mp part
  have seed_in : seed ∈ inside := same ▸ Ports.flood_exact.mpr ⟨available,.refl⟩
  obtain ⟨r,listed,hr⟩ := List.mem_flatMap.mp (Ports.mem_interiorNames.mp available).1
  rcases List.mem_append.mp listed with region | outer
  · rcases local_names region hr with rfl | ⟨n,hn,h⟩
    · exact seed_in
    · have inSpoke : seed ∈ Names (spoke n) := by
        rcases h with rfl | rfl <;> simp [Names,Pivot.rowNames,spoke]
      have spoke_used : spoke n ∈ (place q).1.1 :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hn))
      exact zero _ spoke_used ((Ports.touches_exact ..).mpr ⟨seed,inSpoke,seed_in⟩)
        (by simp [Names,Pivot.rowNames,spoke])
  · obtain rfl := List.mem_singleton.mp outer
    have touch := (Ports.touches_exact ..).mpr ⟨seed,hr,seed_in⟩
    have h := closed exteriorRow (List.mem_filter.mpr ⟨listed,touch⟩) 1
      (by simp [exteriorRow,Pivot.rowNames])
    change 1 ∈ inside ∨ 1 = coreName q.2.1 ∨ 1 = coreName q.2.2 at h
    have left := core_low q.2.1
    have right := core_low q.2.2
    rcases h with pin | pin | pin
    · exact (first pin).elim
    · omega
    · omega

theorem place_single (q : Query) (apart : q.2.1 ≠ q.2.2) : HasSingleRegion (place q) := by
  have key : q.2.1 ∈ Ports.Closure.keys q := by simp [Ports.Closure.keys]
  have live : spoke q.2.1 ∈ (place q).1.1 :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem key))
  have hub : 0 ∈ Pivot.names (place q).1.1 :=
    List.mem_flatMap.mpr ⟨_,live,by simp [Pivot.rowNames,spoke]⟩
  have lo := core_low q.2.1
  have hi := core_low q.2.2
  have pure : interior q 0 := by
    refine ⟨.inl rfl,?_,?_⟩
    · change 0 ≠ coreName q.2.1
      omega
    · change 0 ≠ coreName q.2.2
      omega
  obtain ⟨part,active,seed⟩ := Ports.Bundle.gathered_exact.mp (gathered_contains_isolated (separated q) pure hub)
  refine ⟨fun h => apart (coreName_injective h),part,active,fun other h => ?_⟩
  exact Ports.parts_disjoint (Ports.Bundle.withinPins_exact.mp h).1
    (Ports.Bundle.withinPins_exact.mp active).1 (all_parts_have_hub q h) seed

theorem scoped_pinned_exact (q : Query) (shape : ∀ r ∈ q.1, (Names r).Nodup) :
    Pinned (regionQuery (place q)) ↔ Pinned q := by
  change Pinned ((regionQuery (place q)).1,(place q).2) ↔ _
  rw [scoped_rows_exact q shape]
  exact local_exact q

private theorem mem_spoke {n x : Nat} :
    x ∈ Names (spoke n) ↔ x = coreName n ∨ x = 0 ∨ x = leafName n := by
  simp [Names,Pivot.rowNames,spoke]

private theorem source_name {r : Triple} {n : Nat} (h : coreName n ∈ Names (Pivot.rename coreName r)) :
    n ∈ Names r := by
  rw [names_rename] at h
  obtain ⟨w,live,same⟩ := List.mem_map.mp h
  exact coreName_injective same ▸ live

private theorem mixed_name {r : Triple} {n x : Nat}
    (source : x ∈ Names (Pivot.rename coreName r)) (bridge : x ∈ Names (spoke n)) :
    x = coreName n := by
  rw [names_rename] at source
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp source
  rcases mem_spoke.mp bridge with h | h | h
  · exact h
  · unfold coreName at h
    omega
  · unfold coreName leafName at h
    omega

private theorem shared_spoke {m n x : Nat}
    (left : x ∈ Names (spoke m)) (right : x ∈ Names (spoke n)) (off : x ≠ 0) : m = n := by
  have offHub (i : Nat) (hit : x ∈ Names (spoke i)) : x = coreName i ∨ x = leafName i := by
    rcases mem_spoke.mp hit with core | hub | leaf
    · exact .inl core
    · exact (off hub).elim
    · exact .inr leaf
  rcases offHub m left with hl | hl <;> rcases offHub n right with hr | hr <;>
    simp only [coreName,leafName] at hl hr <;> omega

theorem localRows_linear (q : Query) (source : Linear q.1) : Linear (localRows q) := by
  refine ⟨?_,?_⟩
  · intro r used
    rcases List.mem_append.mp used with base | added
    · obtain ⟨s,live,rfl⟩ := List.mem_map.mp base
      rw [names_rename]
      exact List.Nodup.map coreName_injective (source.1 s live)
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp added
      have coreZero : coreName n ≠ 0 := by unfold coreName; omega
      have coreLeaf : coreName n ≠ leafName n := by unfold coreName leafName; omega
      have leafZero : 0 ≠ leafName n := by unfold leafName; omega
      change [coreName n,0,leafName n].Nodup
      simp [List.nodup_cons,coreZero,coreLeaf,leafZero]
  · intro r rUsed s sUsed x xr y yr apart xs ys
    rcases List.mem_append.mp rUsed with oldR | newR <;>
      rcases List.mem_append.mp sUsed with oldS | newS
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp oldR
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp oldS
      rw [names_rename] at xr yr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp xr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp yr
      have distinct : x ≠ y := fun same => apart (congrArg coreName same)
      exact congrArg (Pivot.rename coreName) (source.2 r hr s hs x hx y hy distinct (source_name xs) (source_name ys))
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp oldR
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp newS
      exact (apart ((mixed_name xr xs).trans (mixed_name yr ys).symm)).elim
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp newR
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp oldS
      exact (apart ((mixed_name xs xr).trans (mixed_name ys yr).symm)).elim
    · obtain ⟨m,_,rfl⟩ := List.mem_map.mp newR
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp newS
      apply congrArg spoke
      by_cases isHub : x = 0
      · exact shared_spoke yr ys (fun h => apart (isHub.trans h.symm))
      · exact shared_spoke xr xs isHub

theorem scoped_linear (q : Query) (source : Linear q.1) : Linear (regionQuery (place q)).1 := by
  rw [scoped_rows_exact q source.1]
  exact localRows_linear q source

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
