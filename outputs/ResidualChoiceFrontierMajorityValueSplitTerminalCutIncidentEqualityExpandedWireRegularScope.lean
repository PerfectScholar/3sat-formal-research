import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularConnector

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form Triple Source)
open SingleScope (Located coreName coreName_injective exteriorRow regionQuery HasSingleRegion)

def localRows (q : Query) : Form :=
  q.1.map (Pivot.rename coreName) ++ (Ports.Closure.keys q).flatMap connector

def place (q : Query) : Located :=
  ((localRows q ++ [exteriorRow],1,2),(coreName q.2.1,coreName q.2.2))

def NoSingletonName (f : Form) : Prop :=
  ∀ x ∈ Pivot.names f, ∃ r ∈ f, ∃ s ∈ f, r ≠ s ∧ x ∈ Names r ∧ x ∈ Names s

private theorem tag_of_name {n x : Nat} {r : Triple} (used : r ∈ connector n) (hx : x ∈ Names r) :
    ∃ k : Tag, x = name n k := by
  obtain ⟨t,_,rfl⟩ := connector_mem.mp used
  rw [placement_names] at hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨k,rfl⟩

private theorem in_attachment {q : Query} {n : Nat} {r : Triple} (key : n ∈ Ports.Closure.keys q)
    (used : r ∈ connector n) : r ∈ localRows q :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,key,used⟩)

theorem local_name_at_connector {q : Query} {r : Triple} {x : Nat} (used : r ∈ localRows q) (hx : x ∈ Names r) :
    ∃ n ∈ Ports.Closure.keys q, ∃ k : Tag, x = name n k := by
  rcases List.mem_append.mp used with original | added
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
    rw [names_rename] at hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    exact ⟨n,List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨s,hs,hn⟩))),1,rfl⟩
  · obtain ⟨n,hn,hr⟩ := List.mem_flatMap.mp added
    exact ⟨n,hn,tag_of_name hr hx⟩

private theorem local_range {q : Query} {r : Triple} {x : Nat} (used : r ∈ localRows q) (hx : x ∈ Names r) :
    x = 0 ∨ 4 ≤ x := by
  obtain ⟨n,_,k,rfl⟩ := local_name_at_connector used hx
  exact name_range n k

theorem localRows_noSingleton (q : Query) : NoSingletonName (localRows q) := by
  intro x active
  obtain ⟨r,used,hx⟩ := List.mem_flatMap.mp active
  obtain ⟨n,hn,k,rfl⟩ := local_name_at_connector used hx
  obtain ⟨v,hv,w,hw,apart,one,two⟩ := connector_repeats n k
  exact ⟨v,in_attachment hn hv,w,in_attachment hn hw,apart,one,two⟩

theorem spoke_singleton_control (q : Query) {n : Nat} (active : n ∈ Ports.Closure.keys q) :
    SingleScope.spoke n ∈ SingleScope.localRows q ∧
    SingleScope.leafName n ∈ Names (SingleScope.spoke n) ∧
    ∀ r ∈ SingleScope.localRows q, SingleScope.leafName n ∈ Names r → r = SingleScope.spoke n := by
  refine ⟨List.mem_append_right _ (List.mem_map_of_mem active),by simp [Pivot.rowNames,SingleScope.spoke],?_⟩
  intro r used leaf
  rcases List.mem_append.mp used with original | added
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp original
    rw [names_rename] at leaf
    obtain ⟨k,_,he⟩ := List.mem_map.mp leaf
    unfold coreName SingleScope.leafName at he
    omega
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp added
    simp only [Names,Pivot.rowNames,SingleScope.spoke,List.mem_cons,List.not_mem_nil,or_false] at leaf
    rcases leaf with h | h | h
    · unfold coreName SingleScope.leafName at h
      omega
    · unfold SingleScope.leafName at h
      omega
    · have same : n = k := by unfold SingleScope.leafName at h; omega
      subst k
      rfl

private theorem followsTerminal_residue (n : Nat) (k : Tag) (aux : 2 ≤ k.val) :
    (name n k % 8 = 5 ∨ name n k % 8 = 3) ↔ followsTerminal k = true := by
  fin_cases k
  · change 2 ≤ 0 at aux
    omega
  · change 2 ≤ 1 at aux
    omega
  · change ((8*n+5) % 8 = 5 ∨ (8*n+5) % 8 = 3) ↔ true = true
    rw [Nat.mul_add_mod_self_left]
    decide
  · change ((8*n+7) % 8 = 5 ∨ (8*n+7) % 8 = 3) ↔ false = true
    rw [Nat.mul_add_mod_self_left]
    decide
  · change ((8*n+9) % 8 = 5 ∨ (8*n+9) % 8 = 3) ↔ false = true
    rw [Nat.mul_add_mod_self_left]
    decide
  · change ((8*n+11) % 8 = 5 ∨ (8*n+11) % 8 = 3) ↔ true = true
    rw [Nat.mul_add_mod_self_left]
    decide

theorem local_exact (q : Query) : Pinned (localRows q,(place q).2) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,lo,hi⟩
    exact ⟨a ∘ coreName,fun r hr => model _ (List.mem_append_left _ (List.mem_map_of_mem hr)),lo,hi⟩
  · rintro ⟨a,model,lo,hi⟩
    let value (x : Nat) : Bool :=
      if x % 2 = 0 then a ((x-4)/2) else if x % 8 = 5 ∨ x % 8 = 3 then a ((x-5)/8) else a 0
    have core (n : Nat) : value (coreName n) = a n := by
      have even : coreName n % 2 = 0 := by unfold coreName; omega
      have decodes : (coreName n-4)/2 = n := by unfold coreName; omega
      simp [value,even,decodes]
    have hub : value 0 = a 0 := rfl
    have privateValue (n : Nat) (k : Tag) (hk : 2 ≤ k.val) :
        value (name n k) = if followsTerminal k then value (coreName n) else value 0 := by
      have a₀ : k.val ≠ 0 := by omega
      have a₁ : k.val ≠ 1 := by omega
      have key := k.isLt
      have read : name n k = 8*n+2*(k.val-2)+5 := by rw [name,ite_eq_right a₀,ite_eq_right a₁]
      have odd : name n k % 2 ≠ 0 := by rw [read]; omega
      have decoded : (name n k-5)/8 = n := by rw [read]; omega
      rw [core,hub]
      simp only [value,odd,ite_false,decoded,followsTerminal_residue n k hk]
    have same : value ∘ coreName = a := funext core
    refine ⟨value,?_,(core _).trans lo,(core _).trans hi⟩
    intro r hr
    rcases List.mem_append.mp hr with base | added
    · obtain ⟨s,used,rfl⟩ := List.mem_map.mp base
      change SignedSharing.rowHolds s (value ∘ coreName)
      rw [same]
      exact model s used
    · obtain ⟨n,_,used⟩ := List.mem_flatMap.mp added
      exact connector_model n value (privateValue n) r used

theorem place_ambient_pinned (q : Query) : Pinned (place q).1 := by
  let a (x : Nat) : Bool := (x == 1) || (x == 3)
  refine ⟨a,?_,rfl,rfl⟩
  intro r used
  rcases List.mem_append.mp used with inside | outside
  · apply (Ports.row_congr (b := fun _ => false) ?_).mpr (.inl rfl)
    intro x hx
    have ranged := local_range inside hx
    have h₁ : x ≠ 1 := by rcases ranged with h | h <;> omega
    have h₃ : x ≠ 3 := by rcases ranged with h | h <;> omega
    simp [a,h₁,h₃]
  · obtain rfl := List.mem_singleton.mp outside
    exact .inr rfl

theorem localRows_count (q : Query) :
    (localRows q).length = q.1.length + 4 * (Ports.Closure.keys q).length := by
  have attachments (keys : List Nat) : (keys.flatMap connector).length = 4 * keys.length := by
    induction keys with
    | nil => rfl
    | cons n tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.mul_succ]
      have count : (connector n).length = 4 := by simp [connector,pattern]
      omega
  simp only [localRows,List.length_append,List.length_map,attachments]

private theorem preimage {r : Triple} {n : Nat} (h : coreName n ∈ Names (Pivot.rename coreName r)) :
    n ∈ Names r := by
  rw [names_rename] at h
  obtain ⟨w,live,same⟩ := List.mem_map.mp h
  exact coreName_injective same ▸ live

private theorem mixed_share {n x : Nat} {a b : Triple} (old : x ∈ Names (Pivot.rename coreName a))
    (used : b ∈ connector n) (new : x ∈ Names b) : x = coreName n := by
  obtain ⟨k,hk⟩ := tag_of_name used new
  rw [names_rename] at old
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp old
  obtain ⟨_,rfl⟩ := name_eq_core hk.symm
  rfl

private theorem share_across_connectors {m n x : Nat} {r s : Triple} (different : m ≠ n)
    (left : r ∈ connector m) (right : s ∈ connector n) (hr : x ∈ Names r) (hs : x ∈ Names s) :
    x = 0 := by
  obtain ⟨k,rfl⟩ := tag_of_name left hr
  obtain ⟨j,eq⟩ := tag_of_name right hs
  have zero := (name_eq eq).2.resolve_right different
  simp only [zero,name_hub]

theorem localRows_linear (q : Query) (linear : Linear q.1) : Linear (localRows q) := by
  refine ⟨?_,?_⟩
  · intro r used
    rcases List.mem_append.mp used with original | added
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
      rw [names_rename]
      exact List.Nodup.map coreName_injective (linear.1 s hs)
    · obtain ⟨n,_,hr⟩ := List.mem_flatMap.mp added
      exact (connector_linear n).1 r hr
  · intro r hr s hs x xr y yr apart xs ys
    rcases List.mem_append.mp hr with oldR | newR <;> rcases List.mem_append.mp hs with oldS | newS
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp oldR
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp oldS
      rw [names_rename] at xr yr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp xr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp yr
      have sep : u ≠ v := fun h => apart (congrArg coreName h)
      exact congrArg (Pivot.rename coreName) (linear.2 a ha b hb u hu v hv sep (preimage xs) (preimage ys))
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp oldR
      obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp newS
      exact (apart ((mixed_share xr hb xs).trans (mixed_share yr hb ys).symm)).elim
    · obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp newR
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp oldS
      exact (apart ((mixed_share xs ha xr).trans (mixed_share ys ha yr).symm)).elim
    · obtain ⟨m,_,ha⟩ := List.mem_flatMap.mp newR
      obtain ⟨n,_,hb⟩ := List.mem_flatMap.mp newS
      by_cases same : m = n
      · subst n
        exact (connector_linear m).2 r ha s hb x xr y yr apart xs ys
      · exact (apart ((share_across_connectors same ha hb xr xs).trans
          (share_across_connectors same ha hb yr ys).symm)).elim

private def interior (q : Query) (x : Nat) : Prop :=
  (x = 0 ∨ 4 ≤ x) ∧ x ≠ (place q).2.1 ∧ x ≠ (place q).2.2

private theorem separated (q : Query) : IsolatedNames (place q).1 (place q).2 (interior q) := by
  refine ⟨fun _ h => h.2,?_,?_⟩
  · intro x hx
    change x ≠ 1 ∧ x ≠ 2
    rcases hx.1 with eq | low <;> omega
  · intro r listed x hx hi y hy
    have inside : r ∈ localRows q := by
      rcases List.mem_append.mp listed with used | ext
      · exact used
      · obtain rfl := List.mem_singleton.mp ext
        simp only [exteriorRow,Names,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hi.1 with h | h <;> omega
    by_cases left : y = (place q).2.1
    · exact .inr (.inl left)
    by_cases right : y = (place q).2.2
    · exact .inr (.inr right)
    exact .inl ⟨local_range inside hy,left,right⟩

private theorem escapes_ports {r : Triple} (shape : (Names r).Nodup) (p : Ports.Ends) :
    ∃ x ∈ Names r, x ≠ p.1 ∧ x ≠ p.2 := by
  obtain ⟨x,y,z⟩ := r
  by_contra! all
  have on (n : Nat) (live : n ∈ Names (x,y,z)) : n = p.1 ∨ n = p.2 := by
    by_cases lo : n = p.1
    · exact .inl lo
    · exact .inr (all n live lo)
  have a := on x (by simp [Names,Pivot.rowNames])
  have b := on y (by simp [Names,Pivot.rowNames])
  have c := on z (by simp [Names,Pivot.rowNames])
  simp only [Names,Pivot.rowNames,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or] at shape
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> omega

theorem scoped_rows_exact (q : Query) (linear : Linear q.1) :
    (regionQuery (place q)).1 = localRows q := by
  let inside := Ports.Bundle.gathered (place q).1 (place q).2
  have each (r : Triple) (used : r ∈ localRows q) : Ports.touches inside r = true := by
    obtain ⟨x,hx,lo,hi⟩ := escapes_ports ((localRows_linear q linear).1 r used) (place q).2
    exact (Ports.touches_exact ..).mpr ⟨x,hx,gathered_contains_isolated (separated q)
      ⟨local_range used hx,lo,hi⟩ (List.mem_flatMap.mpr ⟨r,List.mem_append_left _ used,hx⟩)⟩
  have checked := (Ports.checkRegion_exact ..).mp (Ports.Bundle.gathered_check (place q).1 (place q).2)
  have outside : Ports.touches inside exteriorRow = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have ext : exteriorRow ∈ Ports.body (place q).1.1 inside :=
      List.mem_filter.mpr ⟨List.mem_append_right _ (by simp),hit⟩
    have left := checked.2.2.2.2 _ ext 1 (by simp [exteriorRow,Pivot.rowNames])
    have lo := core_low q.2.1
    have hi := core_low q.2.2
    change 1 ∈ inside ∨ 1 = coreName q.2.1 ∨ 1 = coreName q.2.2 at left
    rcases left with pin | h | h
    · exact checked.2.2.1 pin
    · omega
    · omega
  change ((localRows q ++ [exteriorRow]).filter (Ports.touches inside)) = localRows q
  rw [List.filter_append,List.filter_eq_self.mpr each]
  simp [outside]

private theorem every_part_has_hub (q : Query) {inside : Ports.Names}
    (present : inside ∈ Ports.Bundle.withinPins (place q).1 (place q).2) : 0 ∈ inside := by
  obtain ⟨part,first,_⟩ := Ports.Bundle.withinPins_exact.mp present
  have closed := Ports.parts_closed part
  have follow {r : Triple} (row : r ∈ (place q).1.1) {x z : Nat}
      (hx : x ∈ Names r) (active : x ∈ inside) (hz : z ∈ Names r)
      (lo : z ≠ (place q).2.1) (hi : z ≠ (place q).2.2) : z ∈ inside :=
    (closed r (List.mem_filter.mpr ⟨row,(Ports.touches_exact ..).mpr ⟨x,hx,active⟩⟩) z hz).resolve_right
      (fun h => h.elim lo hi)
  have lo := core_low q.2.1
  have hi := core_low q.2.2
  have hub_off₁ : 0 ≠ (place q).2.1 := by change 0 ≠ coreName q.2.1; omega
  have hub_off₂ : 0 ≠ (place q).2.2 := by change 0 ≠ coreName q.2.2; omega
  have reach_hub {n : Nat} (key : n ∈ Ports.Closure.keys q) {k : Tag} (off : k ≠ 1)
      (active : name n k ∈ inside) : 0 ∈ inside := by
    obtain ⟨r,hr,hx,hz⟩ := connector_hub (n := n) off
    exact follow (List.mem_append_left _ (in_attachment key hr)) hx active hz hub_off₁ hub_off₂
  obtain ⟨seed,avail,eq⟩ := Ports.parts_exact.mp part
  have seedIn : seed ∈ inside := eq ▸ Ports.flood_exact.mpr ⟨avail,.refl⟩
  obtain ⟨r,used,hr⟩ := List.mem_flatMap.mp (Ports.mem_interiorNames.mp avail).1
  rcases List.mem_append.mp used with region | outer
  · obtain ⟨n,hn,k,rfl⟩ := local_name_at_connector region hr
    by_cases core : k = 1
    · subst k
      obtain ⟨s,hs,hx,hz⟩ := connector_entrance n
      have next : name n 2 ∈ inside := follow
        (List.mem_append_left _ (in_attachment hn hs)) hx seedIn hz
        (aux_avoids_core (by decide)) (aux_avoids_core (by decide))
      exact reach_hub hn (by decide) next
    · exact reach_hub hn core seedIn
  · obtain rfl := List.mem_singleton.mp outer
    have ext := follow used hr seedIn (z := 1) (by simp [exteriorRow,Pivot.rowNames])
      (by change 1 ≠ coreName q.2.1; omega) (by change 1 ≠ coreName q.2.2; omega)
    exact (first ext).elim

theorem place_single (q : Query) (apart : q.2.1 ≠ q.2.2) : HasSingleRegion (place q) := by
  have key : q.2.1 ∈ Ports.Closure.keys q := by simp [Ports.Closure.keys]
  obtain ⟨r,hr,_,hub⟩ := connector_hub (n := q.2.1) (k := 0) (by decide)
  have hub_visible : 0 ∈ Pivot.names (place q).1.1 := List.mem_flatMap.mpr
    ⟨r,List.mem_append_left _ (in_attachment key hr),hub⟩
  have lo := core_low q.2.1
  have hi := core_low q.2.2
  have inside : interior q 0 := by
    refine ⟨.inl rfl,?_,?_⟩
    · change 0 ≠ coreName q.2.1
      omega
    · change 0 ≠ coreName q.2.2
      omega
  obtain ⟨part,present,hit⟩ := Ports.Bundle.gathered_exact.mp
    (gathered_contains_isolated (separated q) inside hub_visible)
  refine ⟨fun h => apart (coreName_injective h),part,present,fun other h => ?_⟩
  exact Ports.parts_disjoint (Ports.Bundle.withinPins_exact.mp h).1
    (Ports.Bundle.withinPins_exact.mp present).1 (every_part_has_hub q h) hit

theorem scoped_pinned_exact (q : Query) (linear : Linear q.1) :
    Pinned (regionQuery (place q)) ↔ Pinned q := by
  change Pinned ((regionQuery (place q)).1,(place q).2) ↔ _
  rw [scoped_rows_exact q linear]
  exact local_exact q

theorem scoped_linear (q : Query) (linear : Linear q.1) : Linear (regionQuery (place q)).1 := by
  rw [scoped_rows_exact q linear]
  exact localRows_linear q linear

theorem scoped_noSingleton (q : Query) (linear : Linear q.1) : NoSingletonName (regionQuery (place q)).1 := by
  rw [scoped_rows_exact q linear]
  exact localRows_noSingleton q

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
