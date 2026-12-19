import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitSupport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 1750000

def endpointAt (u : Nat) (b : Bool) : Nat := 2*u+if b then 1 else 0

private theorem endpoint_div (u : Nat) (b : Bool) : endpointAt u b / 2 = u := by
  cases b <;> simp [endpointAt]; omega

private theorem endpoint_parity (u : Nat) (b : Bool) : endpointAt u b % 2 = if b then 1 else 0 := by
  cases b <;> simp [endpointAt]

private def laneWeight (k : Key) (w : Int) : Int := if k.1 % 2 = k.2 % 2 then w else -w

private theorem edge_sym (x y : Nat) : edge x y = edge y x :=
  (DensePairs.edge_matches x y y x).mpr (.inr ⟨rfl,rfl⟩)

private theorem lane_edge (u v : Nat) (a b : Bool) (w : Int) :
    laneWeight (edge (endpointAt u a) (endpointAt v b)) w = if a = b then w else -w := by
  unfold laneWeight edge
  split <;> cases a <;> cases b <;> simp [endpoint_parity]

private theorem lanes_of_row {r e : Coupling} (h : r ∈ bondRows e) : r.2 = laneWeight r.1 e.2 := by
  simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (lane_edge e.1.1 e.1.2 false false e.2).symm
  · exact (lane_edge e.1.1 e.1.2 false true e.2).symm
  · exact (lane_edge e.1.1 e.1.2 true false e.2).symm
  · exact (lane_edge e.1.1 e.1.2 true true e.2).symm

private theorem row_at (e : Coupling) (a b : Bool) :
    (edge (endpointAt e.1.1 a) (endpointAt e.1.2 b),if a = b then e.2 else -e.2) ∈ bondRows e := by
  cases a <;> cases b
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem lookup_of_coherent {es : List Coupling} {x y : Nat} {w : Int}
    (seen : (edge x y,w) ∈ es) (coh : ∀ r ∈ es, r.1 = edge x y → r.2 = w) :
    TwoClasses.lookupWeight es x y = w := by
  unfold TwoClasses.lookupWeight
  cases hit : es.find? (fun r => r.1 == edge x y) with
  | none =>
    have miss := List.find?_eq_none.mp hit _ seen
    simp at miss
  | some r =>
    have yes := List.find?_some (p := fun r : Coupling => r.1 == edge x y) hit
    exact coh r (List.mem_of_find?_eq_some hit) (beq_iff_eq.mp yes)

theorem compiled_lookup {m : Model} {e : Coupling} {u v : Nat} (distinct : u ≠ v)
    (he : e ∈ m.2) (names : edge u v = edge e.1.1 e.1.2)
    (coh : ∀ c ∈ m.2, edge c.1.1 c.1.2 = edge e.1.1 e.1.2 → c.2 = e.2) (a b : Bool) :
    TwoClasses.lookupWeight (compile m) (endpointAt u a) (endpointAt v b) = if a = b then e.2 else -e.2 := by
  let k := edge (endpointAt u a) (endpointAt v b)
  have project : owners k = edge u v := by rw [owners_edge,endpoint_div,endpoint_div]
  have row : (k,if a = b then e.2 else -e.2) ∈ bondRows e := by
    rcases edge_orientation names with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · subst u; subst v; exact row_at e a b
    · subst u; subst v
      simpa only [k,edge_sym (endpointAt e.1.1 b) (endpointAt e.1.2 a),eq_comm (a := b) (b := a)] using row_at e b a
  have used : (k,if a = b then e.2 else -e.2) ∈ compile m :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,row⟩)
  apply lookup_of_coherent used
  intro r hr hit
  change r.1 = k at hit
  rcases List.mem_append.mp hr with ds | bs
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp ds
    have h := congrArg owners hit
    rw [lock_owners,project] at h
    exact distinct ((edge_orientation h).elim (fun e => e.1.symm.trans e.2) (fun e => e.2.symm.trans e.1)) |>.elim
  · obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp bs
    have owner := (link_owners mem).symm.trans ((congrArg owners hit).trans project)
    rw [lanes_of_row mem,hit,coh c hc (owner.trans names)]
    exact lane_edge u v a b e.2

theorem bias_realized {m : Model} {e : Coupling} {u v : Nat} (distinct : u ≠ v)
    (he : e ∈ m.2) (names : edge u v = edge e.1.1 e.1.2)
    (coh : ∀ c ∈ m.2, edge c.1.1 c.1.2 = edge e.1.1 e.1.2 → c.2 = e.2) :
    bias (compile m) (pairOf u) (pairOf v) = 2*e.2 := by
  have p := compiled_lookup distinct he names coh false false
  have q := compiled_lookup distinct he names coh false true
  change TwoClasses.lookupWeight (compile m) (2*u) (2*v) = e.2 at p
  change TwoClasses.lookupWeight (compile m) (2*u) (2*v+1) = -e.2 at q
  unfold bias parallel crossed pairOf
  dsimp only
  rw [p,q]
  ring

theorem split_bias_realized {m : Model} {e : Coupling} {u v : Nat} (proper : ∀ r ∈ m.2, r.1.1 ≠ r.1.2)
    (distinct : u ≠ v) (he : e ∈ (split m).2) (names : edge u v = edge e.1.1 e.1.2) :
    bias (compile (split m)) (pairOf u) (pairOf v) = 2*e.2 :=
  bias_realized distinct he names (fun _ hc same => split_edge_weights proper hc he same)

theorem split_symmetric (m : Model) (proper : ∀ r ∈ m.2, r.1.1 ≠ r.1.2) :
    RootDebit.symmetricBias (output m).1.2 (output m).2 = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  change (bias (compile (split m)) (pairOf u) (pairOf v) == bias (compile (split m)) (pairOf v) (pairOf u)) = true
  by_cases same : u = v
  · subst v; exact beq_self_eq_true _
  by_cases existsEdge : Touch (split m).2 u v
  · obtain ⟨r,hr,key⟩ := existsEdge
    rw [split_bias_realized proper same hr key,split_bias_realized proper (Ne.symm same) hr ((edge_sym v u).trans key)]
    exact beq_self_eq_true _
  · have left : bias (compile (split m)) (pairOf u) (pairOf v) = 0 := by
      by_contra nz
      exact existsEdge (bias_contact same nz)
    have right : bias (compile (split m)) (pairOf v) (pairOf u) = 0 := by
      by_contra nz
      obtain ⟨r,hr,key⟩ := bias_contact (Ne.symm same) nz
      exact existsEdge ⟨r,hr,(edge_sym u v).trans key⟩
    rw [left,right]
    exact beq_self_eq_true _

#print axioms compiled_lookup
#print axioms split_bias_realized
#print axioms split_symmetric

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
