import ResidualNAEQuadraticCliqueSymmetricPairNormalizeRead
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitHardImage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 1900000

def linkPart (m : Model) : List Coupling := (split m).2.flatMap bondRows

private theorem edge_ordered {x y : Nat} (lt : x < y) : edge x y = (x,y) :=
  ite_eq_left lt.le

private theorem bond_names (b : Coupling) (lt : b.1.1 < b.1.2) :
    (bondRows b).map Prod.fst = [(2*b.1.1,2*b.1.2),(2*b.1.1,2*b.1.2+1),
      (2*b.1.1+1,2*b.1.2),(2*b.1.1+1,2*b.1.2+1)] := by
  simp only [bondRows,linkRows,uniformRow,pairOf,List.map_cons,List.map_nil,edge_ordered (by omega : 2*b.1.1 < 2*b.1.2),
    edge_ordered (by omega : 2*b.1.1 < 2*b.1.2+1),edge_ordered (by omega : 2*b.1.1+1 < 2*b.1.2),
    edge_ordered (by omega : 2*b.1.1+1 < 2*b.1.2+1)]

theorem lock_name (d : Nat × Int) : (lockRow d).1 = pairOf d.1 :=
  edge_ordered (by simp [pairOf])

theorem ordered_compile_rows {m : Model} (ordered : ∀ b ∈ m.2, b.1.1 < b.1.2) :
    ∀ r ∈ compile m, r.1.1 < r.1.2 := by
  intro r h
  rcases List.mem_append.mp h with locks | links
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp locks
    rw [lock_name]
    simp [pairOf]
  · obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp links
    have order := ordered b hb
    have names := List.mem_map_of_mem (f := Prod.fst) used
    rw [bond_names b order] at names
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at names
    rcases names with eq | eq | eq | eq <;> rw [eq] <;> dsimp only <;> omega

theorem compile_link_keys_unique {m : Model} (ordered : ∀ b ∈ m.2, b.1.1 < b.1.2)
    (uniqueKeys : (m.2.map Prod.fst).Nodup) :
    ((m.2.flatMap bondRows).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro b hb
    rw [bond_names b (ordered b hb)]
    simp [List.nodup_cons,Prod.mk.injEq]
  · have unique := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp (uniqueKeys))
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb differ
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp hq
    have h := ((link_owners hr).symm.trans (congrArg owners eq.symm)).trans (link_owners hs)
    exact differ ((edge_ordered (ordered a ha)).symm.trans (h.trans (edge_ordered (ordered b hb))))

theorem compile_row_sorted (m : Model) : ∀ r ∈ compile (split m), r.1.1 < r.1.2 :=
  ordered_compile_rows (fun _ hb => split_bond_sorted hb)

theorem link_part_keys_unique {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) :
    ((linkPart m).map Prod.fst).Nodup :=
  compile_link_keys_unique (fun _ hb => split_bond_sorted hb) (split_bond_keys_unique proper)

private theorem separate_from_lock {u v : Nat} (distinct : u/2 ≠ v/2) (d : Nat × Int) :
    (lockRow d).1 ≠ edge u v := by
  intro eq
  have names := (lock_owners d).symm.trans ((congrArg owners eq).trans (owners_edge u v))
  exact distinct ((edge_orientation names).elim (fun h => h.1.symm.trans h.2) (fun h => h.2.symm.trans h.1))

theorem link_owners_distinct {m : Model} {r : Coupling} (hr : r ∈ linkPart m) : r.1.1/2 ≠ r.1.2/2 := by
  obtain ⟨b,hb,member⟩ := List.mem_flatMap.mp hr
  have apart := (split_bond_sorted hb).ne
  rcases edge_orientation (link_owners member) with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact apart
  · exact apart.symm

theorem normalized_compile_cross_row {m : Model} (t : Int) (ordered : ∀ b ∈ m.2, b.1.1 < b.1.2)
    (uniqueKeys : (m.2.map Prod.fst).Nodup) {r : Coupling}
    (apart : r.1.1/2 ≠ r.1.2/2) : r ∈ (Budget.normalize (t,compile m)).2 ↔ r ∈ (m.2.flatMap bondRows) ∧ r.2 ≠ 0 := by
  have read := normalize_row_iff (e := (t,compile m)) (ordered_compile_rows ordered) r.1 r.2
  have noLock : ∀ s ∈ m.1.map lockRow, s.1 ≠ r.1 := by
    intro s hs eq
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hs
    rw [lock_name] at eq
    have p := congrArg (fun x : Key => x.1/2) eq
    have q := congrArg (fun x : Key => x.2/2) eq
    change (2*d.1)/2 = r.1.1/2 at p
    change (2*d.1+1)/2 = r.1.2/2 at q
    omega
  have weight : summedWeight (t,compile m).2 r.1 = summedWeight ((m.2.flatMap bondRows)) r.1 := by
    change summedWeight ((m.1.map lockRow)++(m.2.flatMap bondRows)) r.1 = _
    rw [summedWeight_append,summedWeight_absent noLock,zero_add]
  change (r.1,r.2) ∈ (Budget.normalize (t,compile m)).2 ↔ _
  rw [read,weight]
  constructor
  · rintro ⟨_,nz,eq⟩
    have present : ∃ s ∈ (m.2.flatMap bondRows), s.1 = r.1 := by
      by_contra absent
      exact nz (eq.trans (summedWeight_absent (fun s hs same => absent ⟨s,hs,same⟩)))
    obtain ⟨s,hs,name⟩ := present
    have val := summedWeight_unique (compile_link_keys_unique ordered uniqueKeys) hs
    rw [name] at val
    exact ⟨(Prod.ext name (eq.trans val).symm : s = r) ▸ hs,nz⟩
  · rintro ⟨hr,nz⟩
    refine ⟨ordered_compile_rows ordered r (List.mem_append_right _ hr),nz,?_⟩
    exact (summedWeight_unique (compile_link_keys_unique ordered uniqueKeys) hr).symm

theorem normalized_cross_row {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {r : Coupling}
    (apart : r.1.1/2 ≠ r.1.2/2) : r ∈ (Budget.normalize (output m).1).2 ↔ r ∈ linkPart m ∧ r.2 ≠ 0 :=
  normalized_compile_cross_row _ (fun _ hb => split_bond_sorted hb) (split_bond_keys_unique proper) apart

theorem normalized_split_cross {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {u v : Nat}
    (distinct : u/2 ≠ v/2) :
    TwoClasses.lookupWeight (Budget.normalize (output m).1).2 u v = TwoClasses.lookupWeight (output m).1.2 u v := by
  rw [normalized_lookup (compile_row_sorted m) (fun eq => distinct (congrArg (· / 2) eq))]
  change summedWeight (((split m).1.map lockRow)++linkPart m) (edge u v) =
    TwoClasses.lookupWeight (((split m).1.map lockRow)++linkPart m) u v
  have noLock : ∀ r ∈ (split m).1.map lockRow, r.1 ≠ edge u v := by
    intro r hr
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
    exact separate_from_lock distinct d
  rw [summedWeight_append,summedWeight_absent noLock,zero_add]
  unfold TwoClasses.lookupWeight
  have miss : ((split m).1.map lockRow).find? (fun r => r.1 == edge u v) = none :=
    List.find?_eq_none.mpr (fun r hr yes => noLock r hr (beq_iff_eq.mp yes))
  rw [List.find?_append,miss]
  change summedWeight (linkPart m) (edge u v) = (((linkPart m).find? (fun r => r.1 == edge u v)).map Prod.snd).getD 0
  cases hit : (linkPart m).find? (fun r => r.1 == edge u v) with
  | none =>
    exact summedWeight_absent (fun r hr eq => List.find?_eq_none.mp hit r hr (beq_iff_eq.mpr eq))
  | some r =>
    have name : r.1 = edge u v := beq_iff_eq.mp (List.find?_some (p := fun r : Coupling => r.1 == edge u v) hit)
    rw [← name]
    exact summedWeight_unique (link_part_keys_unique proper) (List.mem_of_find?_eq_some hit)

theorem normalized_split_bias {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {p q : Key}
    (hp : p ∈ keys m) (hq : q ∈ keys m) (distinct : p ≠ q) :
    bias (Budget.normalize (output m).1).2 p q = bias (output m).1.2 p q := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  have apart : u ≠ v := fun h => distinct (congrArg pairOf h)
  unfold bias parallel crossed pairOf
  simp only [normalized_split_cross proper (by omega : (2*u)/2 ≠ (2*v)/2),
    normalized_split_cross proper (by omega : (2*u)/2 ≠ (2*v+1)/2)]

theorem normalized_bond_lookup {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {r : Coupling}
    {u v : Nat} (distinct : u ≠ v) (hr : r ∈ (split m).2) (names : edge u v = edge r.1.1 r.1.2) (a b : Bool) :
    TwoClasses.lookupWeight (Budget.normalize (output m).1).2 (endpointAt u a) (endpointAt v b) =
      if a = b then r.2 else -r.2 := by
  have diff : endpointAt u a/2 ≠ endpointAt v b/2 := by cases a <;> cases b <;> simp [endpointAt] <;> omega
  rw [normalized_split_cross proper diff]
  exact compiled_lookup distinct hr names (fun _ hc eq => split_edge_weights proper hc hr eq) a b

theorem normalized_lookup_no_contact {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {u v : Nat}
    (apart : u/2 ≠ v/2) (off : ¬Touch (split m).2 (u/2) (v/2)) :
    TwoClasses.lookupWeight (Budget.normalize (output m).1).2 u v = 0 := by
  rw [normalized_split_cross proper apart]
  by_contra nz
  have hu : 2*(u/2)+u%2 = u := by omega
  have hv : 2*(v/2)+v%2 = v := by omega
  exact off (lookup_contact apart (by omega : u%2 ≤ 1) (by omega : v%2 ≤ 1) (by rwa [hu,hv]))

#print axioms compile_row_sorted
#print axioms link_part_keys_unique
#print axioms normalized_cross_row
#print axioms normalized_split_cross
#print axioms normalized_split_bias
#print axioms normalized_bond_lookup
#print axioms ordered_compile_rows
#print axioms compile_link_keys_unique
#print axioms normalized_compile_cross_row
#print axioms normalized_lookup_no_contact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
