import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1900000

def wireKeys (n : Nat) : List Key :=
  (List.finRange n).flatMap fun i =>
    (List.range (width n-1)).map fun j => (address i j,address i (j+1))

def contactKeys {n : Nat} (label : Fin n → Nat) : List Key :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j) && (label i == label j)).map
      fun j => (address i (2*j.val+2),address j (2*i.val+3))

theorem sync_keys_append (ts : List UnitTerm) :
    syncKeys ts = wireKeys (2*ts.length) ++ contactKeys (termLabel ts) := by
  simp only [syncKeys,events,wireKeys,contactKeys,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,ends]

def endpoint (right : Bool) (p : Key) : Nat := if right then p.2 else p.1

private theorem flat_keys_nodup {α β : Type} {xs : List α} {ys : α → List β} {f : α → β → Nat}
    (xd : xs.Nodup) (yd : ∀ x ∈ xs, (ys x).Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys x, ∀ u ∈ xs, ∀ v ∈ ys u, f x y = f u v → x = u ∧ y = v) :
    (xs.flatMap fun x => (ys x).map (f x)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    exact ((List.nodup_map_iff_inj_on (yd x hx)).mpr
      (fun y hy v hv h => (inj x hx y hy x hx v hv h).2))
  · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp xd)
    intro x u hx hu apart
    apply List.disjoint_left.mpr
    intro z hz hw
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hz
    obtain ⟨v,hv,eq₂⟩ := List.mem_map.mp hw
    exact apart (inj x hx y hy u hu v hv (eq.trans eq₂.symm)).1

theorem wire_endpoints_nodup (n : Nat) (right : Bool) : ((wireKeys n).map (endpoint right)).Nodup := by
  simp only [wireKeys,List.map_flatMap,List.map_map,Function.comp_def]
  apply flat_keys_nodup (List.nodup_finRange _) (fun _ _ => List.nodup_range)
  intro i _ j hj k _ l hl eq
  have left : j < width n-1 := List.mem_range.mp hj
  have rightRoom : l < width n-1 := List.mem_range.mp hl
  have identify (shift : Nat) (hi : j+shift < width n) (hk : l+shift < width n)
      (same : address i (j+shift) = address k (l+shift)) : i = k ∧ j = l := by
    have div := congrArg (· / width n) same
    have mod := congrArg (· % width n) same
    rw [address_div i hi,address_div k hk] at div
    rw [address_mod i hi,address_mod k hk] at mod
    exact ⟨Fin.ext div,by omega⟩
  cases right
  · exact identify 0 (by omega) (by omega) eq
  · exact identify 1 (by omega) (by omega) eq

theorem contact_endpoints_nodup {n : Nat} (label : Fin n → Nat) (right : Bool) :
    ((contactKeys label).map (endpoint right)).Nodup := by
  simp only [contactKeys,List.map_flatMap,List.map_map,Function.comp_def]
  apply flat_keys_nodup (List.nodup_finRange _) (fun _ _ => (List.nodup_finRange _).filter _)
  intro i _ j hj k _ l hl eq
  have ij : i < j := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1
  have kl : k < l := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hl).2).1
  cases right
  · change address i (2*j.val+2) = address k (2*l.val+2) at eq
    have div := congrArg (· / width n) eq
    have mod := congrArg (· % width n) eq
    rw [address_div i (left_room j),address_div k (left_room l)] at div
    rw [address_mod i (left_room j),address_mod k (left_room l)] at mod
    exact ⟨Fin.ext div,Fin.ext (by omega)⟩
  · change address j (2*i.val+3) = address l (2*k.val+3) at eq
    have div := congrArg (· / width n) eq
    have mod := congrArg (· % width n) eq
    rw [address_div j (right_room ij),address_div l (right_room kl)] at div
    rw [address_mod j (right_room ij),address_mod l (right_room kl)] at mod
    exact ⟨Fin.ext (by omega),Fin.ext div⟩

theorem filtered_projection_length {α : Type} {xs : List α} {f : α → Nat} (nd : (xs.map f).Nodup)
    (v : Nat) : (xs.filter fun a => f a == v).length ≤ 1 := by
  let ys := xs.filter fun a => f a == v
  have yn : (ys.map f).Nodup := nd.sublist (List.filter_sublist.map f)
  have le := yn.length_le_of_subset (l₂ := [v]) (by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp ha).2))
  simpa only [List.length_map,List.length_singleton,ys] using le

theorem wires_at_endpoint (n : Nat) (right : Bool) (v : Nat) :
    ((wireKeys n).filter fun p => endpoint right p == v).length ≤ 1 :=
  filtered_projection_length (wire_endpoints_nodup n right) v

theorem contacts_at_endpoint {n : Nat} (label : Fin n → Nat) (right : Bool) (v : Nat) :
    ((contactKeys label).filter fun p => endpoint right p == v).length ≤ 1 :=
  filtered_projection_length (contact_endpoints_nodup label right) v

#print axioms wire_endpoints_nodup
#print axioms contact_endpoints_nodup
#print axioms wires_at_endpoint
#print axioms contacts_at_endpoint

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
