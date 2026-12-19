import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceGeometry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open ClassCounts
open DensePairs.SoftLock.PairBand (linkRows endpoints)

set_option maxHeartbeats 450000

def highestLockPrice (xs : List Nat) : Int := -4*strength (fromPartition (padInput xs))

def highestLockRoster (xs : List Nat) : List Key := matching (Budget.normalize (hardInstance xs).1).2 (highestLockPrice xs)

private theorem rank_nonempty (xs : List Nat) : 0 < (pairs (items xs)).length := by
  change 0 < (pairs ((0,0)::(1,0)::((xs.zipIdx 2).map fun p => (p.2,p.1)))).length
  simp [pairs_cons]

theorem highest_lock_retains_blocks (xs : List Nat) {i : Nat} (hi : i < (items (padInput xs)).length) :
    blockKeys (padInput xs) i ⊆ highestLockRoster xs := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  let input := padInput xs
  have roleUsed := role_member input hi a.1
  have left : 0 < offset input i+a.2 := by
    have rank := rank_nonempty input
    unfold offset blockStart
    omega
  have right : offset input i+a.2+1 < span (fromPartition input) := by
    have room := local_room_inner input hi
    have small := site_bound ha
    unfold offset
    omega
  have key := normalized_inner_lock roleUsed left right
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨key,beq_self_eq_true _⟩,rfl⟩

theorem normalized_retained_blocks (xs : List Nat) {ps : List Key} (nd : ps.Nodup)
    (sub : ps ⊆ (hardInstance xs).2) (keeps : ∀ i < 7, blockKeys (padInput xs) i ⊆ ps)
    (l : TwoSum.Layout) : ¬TwoSum.Forest.HasForest (Budget.normalize (hardInstance xs).1).2 ps l ∧
      ¬TwoSum.Sparse.BoundedDegree 2 (Budget.normalize (hardInstance xs).1).2 ps l := by
  let raw := (hardInstance xs).1.2
  let after := (Budget.normalize (hardInstance xs).1).2
  have kept (p : Key) (hp : p ∈ ps) (q : Key) (hq : q ∈ ps) (distinct : p ≠ q) :
      bias after p q = bias raw p q := normalized_split_bias (partition_proper _) (sub hp) (sub hq) distinct
  constructor
  · intro fit
    apply retained_blocks_outside_forest xs nd sub keeps l
    apply TwoSum.Forest.peelable_mono fit
    intro p hp q hq apart edge
    change ((q != p) && (bias after p q != TwoSum.rate l p q)) = true
    rw [kept p hp q hq apart.symm]
    exact edge
  · intro degree
    apply retained_blocks_outside_degree_two xs nd sub keeps l
    intro p hp
    have same : TwoSum.Match.neighbours raw l ps p = TwoSum.Match.neighbours after l ps p := by
      unfold TwoSum.Match.neighbours
      apply List.filter_congr
      intro q hq
      by_cases apart : p = q
      · subst q
        simp
      · rw [kept p hp q hq apart]
    change (TwoSum.Match.neighbours raw l ps p).length ≤ 2
    rw [same]
    exact degree p hp

private theorem decline_both {es : List Coupling} {ps : List Key} (live : ps.isEmpty = false)
    (blocking : ∀ l, ¬TwoSum.Forest.HasForest es ps l ∧ ¬TwoSum.Sparse.BoundedDegree 2 es ps l) (t : Int) :
    TwoSum.Forest.autoSolve es ps t = none ∧ TwoSum.Sparse.solve es ps t = none := by
  have f : TwoSum.Forest.discover es ps = none := by
    cases hit : TwoSum.Forest.discover es ps with
    | none => rfl
    | some p =>
      obtain ⟨order,peels⟩ := TwoSum.Forest.discover_sound hit
      exact ((blocking p.1).1 ⟨p.2,order,peels⟩).elim
  have s : TwoSum.Sparse.discover 2 es ps = none := by
    cases hit : TwoSum.Sparse.discover 2 es ps with
    | none => rfl
    | some l => exact ((blocking l).2 (TwoSum.Sparse.discover_sound hit)).elim
  simp [TwoSum.Forest.autoSolve,TwoSum.Sparse.solve,live,f,s]

theorem highest_lock_price_declined (xs : List Nat) (t : Int) :
    TwoSum.Forest.autoSolve (Budget.normalize (hardInstance xs).1).2 (highestLockRoster xs) t = none ∧
    TwoSum.Sparse.solve (Budget.normalize (hardInstance xs).1).2 (highestLockRoster xs) t = none := by
  let ps := highestLockRoster xs
  let es := (Budget.normalize (hardInstance xs).1).2
  have nd : ps.Nodup := matching_nodup (es := es) (Fixed.normalize_canonical (hardInstance xs).1).1 (highestLockPrice xs)
  have sub : ps ⊆ (hardInstance xs).2 := highest_lock_roster_subset (partition_proper (padInput xs))
  have keeps i (hi : i < 7) : blockKeys (padInput xs) i ⊆ ps := highest_lock_retains_blocks xs (hi.trans_le (seven_items xs))
  have used : keySite (padInput xs) 0 (0,3) ∈ ps := keeps 0 (by decide) (List.mem_map_of_mem List.mem_cons_self)
  have live : ps.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,used⟩
  exact decline_both (es := es) live (normalized_retained_blocks xs nd sub keeps) t

theorem highest_lock_trial_declined (xs : List Nat) :
    validateWith TwoSum.Forest.autoCheck (Budget.normalize (hardInstance xs).1) (highestLockRoster xs) = none ∧
    validateWith TwoSum.Sparse.check (Budget.normalize (hardInstance xs).1) (highestLockRoster xs) = none := by
  obtain ⟨forest,sparse⟩ := highest_lock_price_declined xs (-1)
  simp [validateWith,TwoSum.Forest.autoCheck,TwoSum.Sparse.check,forest,sparse]

private theorem price_present {es : List Coupling} {p : Key} {w : Int}
    (h : (p,w) ∈ es) (negative : w < 0) : w ∈ prices es := by
  exact List.mem_eraseDups.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,decide_eq_true negative⟩))

theorem highest_lock_price_present (xs : List Nat) : highestLockPrice xs ∈ prices (Budget.normalize (hardInstance xs).1).2 := by
  have live : 0 < (items (padInput xs)).length := (by decide : 0 < 7).trans_le (seven_items xs)
  have key := highest_lock_retains_blocks xs live (show keySite (padInput xs) 0 (0,3) ∈ blockKeys (padInput xs) 0 from
    List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨r,hr,_⟩ := List.mem_map.mp key
  obtain ⟨hr,eq⟩ := List.mem_filter.mp hr
  have price : r.2 = highestLockPrice xs := beq_iff_eq.mp eq
  have negative : r.2 < 0 := by rw [price]; unfold highestLockPrice strength; omega
  exact price ▸ price_present hr negative

def wirePrice (xs : List Nat) : Int := -2*strength (fromPartition (padInput xs))

private theorem parallel_wire_row {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {u v : Nat}
    (h : (u,v) ∈ wires m) : ((2*u,2*v),-2*strength m) ∈ (Budget.normalize (output m).1).2 := by
  have next := (wire_nodes h).2.2
  have b : ((u,v),-2*strength m) ∈ (split m).2 := List.mem_append_right _ (List.mem_map_of_mem h)
  have key : edge (2*u) (2*v) = (2*u,2*v) := ite_eq_left (by omega : 2*u ≤ 2*v)
  have seen : ((2*u,2*v),-2*strength m) ∈ bondRows ((u,v),-2*strength m) := by
    rw [← key]
    exact List.mem_cons_self
  apply (normalized_cross_row proper (r := ((2*u,2*v),-2*strength m)) (by dsimp only; omega)).mpr
  exact ⟨List.mem_flatMap.mpr ⟨_,b,seen⟩,by dsimp only; unfold strength; omega⟩

private theorem first_wire_pair (xs : List Nat) :
    let m := fromPartition (padInput xs)
    (atCopy m 0 0,atCopy m 0 1) ∈ wires m ∧ (atCopy m 0 1,atCopy m 0 2) ∈ wires m := by
  let input := padInput xs
  let m := fromPartition input
  have live : 0 < (items input).length := (by decide : 0 < 7).trans_le (seven_items xs)
  have anchor : 0 ∈ vertices (fromPartition input) := role_member input live 0
  have room := local_room_inner input live
  change 2*blockStart (items input) 0+8 < span m at room
  exact ⟨wire_present (m := m) anchor (by omega),wire_present (m := m) anchor (by omega)⟩

theorem wire_price_present (xs : List Nat) : wirePrice xs ∈ prices (Budget.normalize (hardInstance xs).1).2 := by
  apply price_present (parallel_wire_row (partition_proper _) (first_wire_pair xs).1)
  unfold strength
  omega

private theorem overlap_declines {ps : List Key} {u v w : Nat} (apart : u ≠ v) (first : (u,v) ∈ ps) (second : (v,w) ∈ ps) :
    rosterCheck ps = false := by
  apply Bool.eq_false_iff.mpr
  intro check
  have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).2
  have nd : (endpoints ps).Nodup := by
    have equal := (List.eraseDups_sublist (endpoints ps)).eq_of_length len
    exact equal ▸ List.nodup_eraseDups _
  have sep : ps.Pairwise (fun a b : Key => a = b ∨ [a.1,a.2].Disjoint [b.1,b.2]) :=
    (List.nodup_flatMap.mp nd).2.imp Or.inr
  rcases List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) sep (sep.imp (fun h => h.imp Eq.symm List.Disjoint.symm))
    first second with same | disjoint
  · exact apart (congrArg Prod.fst same)
  · have left : v ∈ [u,v] := by simp
    have right : v ∈ [v,w] := by simp
    exact List.disjoint_left.mp disjoint left right

theorem roster_overlap_declines {ps : List Key} {u v w : Nat} (apart : u ≠ v)
    (first : (u,v) ∈ ps) (second : (v,w) ∈ ps) : rosterCheck ps = false :=
  overlap_declines apart first second

theorem model_wire_price_roster_rejected {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    {anchor : Nat} (used : anchor ∈ vertices m) (wide : 3 ≤ span m) :
    rosterCheck (matching (Budget.normalize (output m).1).2 (-2*strength m)) = false := by
  let es := (Budget.normalize (output m).1).2
  let price := -2*strength m
  let u := 2*atCopy m anchor 0
  let v := 2*atCopy m anchor 1
  let w := 2*atCopy m anchor 2
  have first : (u,v) ∈ matching es price := (mem_matching (es := es) (p := (u,v)) (w := price)).mpr
    (parallel_wire_row proper (wire_present (i := 0) used (by omega)))
  have second : (v,w) ∈ matching es price := (mem_matching (es := es) (p := (v,w)) (w := price)).mpr
    (parallel_wire_row proper (wire_present (i := 1) used (by omega)))
  apply overlap_declines _ first second
  simp [u,v,atCopy]

theorem wire_price_roster_rejected (xs : List Nat) :
    rosterCheck (matching (Budget.normalize (hardInstance xs).1).2 (wirePrice xs)) = false := by
  let input := padInput xs
  let m := fromPartition input
  have live : 0 < (items input).length := (by decide : 0 < 7).trans_le (seven_items xs)
  have anchor : 0 ∈ vertices m := role_member input live 0
  have room := local_room_inner input live
  change 2*blockStart (items input) 0+8 < span m at room
  exact model_wire_price_roster_rejected (m := m) (partition_proper input) anchor (by omega)

theorem wire_price_trial_rejected (xs : List Nat) (check : List Coupling → List Key → Bool) :
    validateWith check (Budget.normalize (hardInstance xs).1)
      (matching (Budget.normalize (hardInstance xs).1).2 (wirePrice xs)) = none := by
  simp [validateWith,wire_price_roster_rejected]

#print axioms highest_lock_retains_blocks
#print axioms normalized_retained_blocks
#print axioms highest_lock_price_declined
#print axioms highest_lock_trial_declined
#print axioms highest_lock_price_present
#print axioms wire_price_present
#print axioms model_wire_price_roster_rejected
#print axioms wire_price_roster_rejected
#print axioms wire_price_trial_rejected

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
