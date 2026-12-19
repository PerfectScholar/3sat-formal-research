import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitEnergy
import ResidualNAEQuadraticTwoSumSparseLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (endpoints linkRows)

set_option maxHeartbeats 1750000

def copyNames (m : Model) : List Nat :=
  (vertices m).flatMap fun v => (List.range (span m)).map (atCopy m v)

def keys (m : Model) : List Key := (copyNames m).map pairOf

def output (m : Model) : Energy × List Key := ((constant (split m).1-1,compile (split m)),keys m)

theorem output_exact (m : Model) : Iteration.Feasible (output m).1 ↔ ∃ s, Ternary s ∧ energy m s < 0 :=
  (negative_iff_feasible (split m)).trans (split_negative m)

theorem copy_named {m : Model} {v i : Nat} (vIn : v ∈ vertices m) (iIn : i < span m) :
    atCopy m v i ∈ copyNames m := List.mem_flatMap.mpr
  ⟨v,vIn,List.mem_map.mpr ⟨i,List.mem_range.mpr iIn,rfl⟩⟩

private theorem copy_unique (m : Model) : (copyNames m).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    exact List.nodup_range.map (fun _ _ eq => Nat.add_left_cancel eq)
  · have distinct : (vertices m).Pairwise (· ≠ ·) := List.nodup_eraseDups _
    apply distinct.imp
    intro u v h
    apply List.disjoint_left.mpr
    intro q hq hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨j,hj,same⟩ := List.mem_map.mp hr
    exact h ((copy_div (List.mem_range.mp hi)).symm.trans (same ▸ copy_div (List.mem_range.mp hj)))

theorem endpoint_unique (m : Model) : (endpoints (keys m)).Nodup := by
  simp only [keys,endpoints,List.flatMap_map,pairOf]
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    simp
  · apply (copy_unique m).imp
    intro u v h
    apply List.disjoint_left.mpr
    intro p hp hq
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp hq
    rcases hp with h1 | h1 <;> rcases hq with h2 | h2 <;> omega

theorem wire_slots {m : Model} {x y : Nat} (h : (x,y) ∈ wires m) :
    ∃ v ∈ vertices m, ∃ i, i+1 < span m ∧ x = atCopy m v i ∧ y = atCopy m v (i+1) := by
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  have low := List.mem_range.mp hi
  exact ⟨v,hv,i,by omega,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩

theorem wire_present {m : Model} {v i : Nat} (hv : v ∈ vertices m) (hi : i+1 < span m) :
    (atCopy m v i,atCopy m v (i+1)) ∈ wires m :=
  List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩

theorem port_slots {m : Model} {r : Coupling × Nat} (h : r ∈ m.2.zipIdx) :
    r.1.1.1 ∈ vertices m ∧ r.1.1.2 ∈ vertices m ∧ 2*r.2 < span m ∧ 2*r.2+1 < span m := by
  have idx := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨u,v⟩ := nodes_of_bond (List.mem_of_getElem? idx)
  have small := (List.getElem?_eq_some_iff.mp idx).1
  exact ⟨u,v,by unfold span; omega,by unfold span; omega⟩

theorem edge_orientation {a b x y : Nat} (h : edge a b = edge x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  unfold edge at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> tauto

private theorem even_copy (m : Model) (v i : Nat) : atCopy m v i % 2 = i % 2 := by
  unfold atCopy
  have even : span m % 2 = 0 := by unfold span; omega
  simp [Nat.add_mod,Nat.mul_mod,even]

theorem moved_nodes {m : Model} {p : Coupling × Nat} (h : p ∈ m.2.zipIdx) :
    (movedBond m p).1.1 ∈ copyNames m ∧ (movedBond m p).1.2 ∈ copyNames m ∧
    (movedBond m p).1.1 < (movedBond m p).1.2 := by
  obtain ⟨ha,hb,lo,hi⟩ := port_slots h
  have a := copy_named ha lo
  have b := copy_named hb hi
  have ap := even_copy m p.1.1.1 (2*p.2)
  have bp := even_copy m p.1.1.2 (2*p.2+1)
  unfold movedBond edge
  split
  · exact ⟨a,b,by dsimp only; omega⟩
  · exact ⟨b,a,by dsimp only; omega⟩

theorem wire_nodes {m : Model} {p : Nat × Nat} (h : p ∈ wires m) :
    p.1 ∈ copyNames m ∧ p.2 ∈ copyNames m ∧ p.1+1 = p.2 := by
  obtain ⟨v,hv,i,hi,x,y⟩ := wire_slots h
  rw [x,y]
  exact ⟨copy_named hv (by omega),copy_named hv hi,by simp [atCopy,Nat.add_assoc]⟩

theorem output_pure {m : Model} (positive : ∀ d ∈ m.1, 0 < d.2) : PureDifferenceFrame (output m) := by
  have member (v : Nat) (h : v ∈ copyNames m) : pairOf v ∈ keys m := List.mem_map_of_mem h
  refine ⟨endpoint_unique m,(split m).1,(split m).2,rfl,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with basic | glue
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp basic
      exact ⟨member _ (copy_named (node_of_unit hr) (span_pos m)),positive r hr⟩
    · obtain ⟨w,hw,which⟩ := List.mem_flatMap.mp glue
      obtain ⟨x,y,_⟩ := wire_nodes hw
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at which
      rcases which with rfl | rfl <;> exact ⟨member _ (by assumption),by unfold strength; omega⟩
  · intro b hb
    rcases List.mem_append.mp hb with basic | glue
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp basic
      obtain ⟨u,v,lt⟩ := moved_nodes hp
      exact ⟨member _ u,member _ v,lt⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp glue
      obtain ⟨u,v,lt⟩ := wire_nodes hp
      exact ⟨member _ u,member _ v,by dsimp only; omega⟩

def Touch (bs : List Coupling) (u v : Nat) : Prop := ∃ r ∈ bs, edge u v = edge r.1.1 r.1.2

private theorem port_indices {m : Model} {p q : Coupling × Nat} (hp : p ∈ m.2.zipIdx) (hq : q ∈ m.2.zipIdx)
    {u : Nat} (left : u = (movedBond m p).1.1 ∨ u = (movedBond m p).1.2)
    (right : u = (movedBond m q).1.1 ∨ u = (movedBond m q).1.2) : p = q := by
  have sides (r : Coupling × Nat) : u = (movedBond m r).1.1 ∨ u = (movedBond m r).1.2 ↔
      u = atCopy m r.1.1.1 (2*r.2) ∨ u = atCopy m r.1.1.2 (2*r.2+1) := by
    unfold movedBond edge
    split <;> simp only [or_comm]
  obtain ⟨_,_,pa,pb⟩ := port_slots hp
  obtain ⟨_,_,qa,qb⟩ := port_slots hq
  have ix : p.2 = q.2 := by
    rcases (sides p).mp left with h | h <;> rcases (sides q).mp right with k | k
    · have eq := congrArg (fun x => x % span m) (h.symm.trans k)
      rw [copy_mod pa,copy_mod qa] at eq
      omega
    · have eq := congrArg (fun x => x % span m) (h.symm.trans k)
      rw [copy_mod pa,copy_mod qb] at eq
      omega
    · have eq := congrArg (fun x => x % span m) (h.symm.trans k)
      rw [copy_mod pb,copy_mod qa] at eq
      omega
    · have eq := congrArg (fun x => x % span m) (h.symm.trans k)
      rw [copy_mod pb,copy_mod qb] at eq
      omega
  have one := List.mem_zipIdx_iff_getElem?.mp hp
  have two := List.mem_zipIdx_iff_getElem?.mp hq
  rw [ix,two] at one
  exact Prod.ext (Option.some.inj one.symm) ix

theorem one_external {m : Model} {u x y : Nat} (first : Touch (lifted m).2 u x)
    (second : Touch (lifted m).2 u y) : x = y := by
  obtain ⟨a,ha,ax⟩ := first
  obtain ⟨b,hb,by'⟩ := second
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  have ax' := edge_orientation ax
  have by'' := edge_orientation by'
  have pIn := ax'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have qIn := by''.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have same := port_indices hp hq pIn qIn
  subst q
  rcases ax' with ⟨u1,x1⟩ | ⟨u1,x1⟩ <;> rcases by'' with ⟨u2,y1⟩ | ⟨u2,y1⟩ <;> omega

theorem contact_three (m : Model) (u : Nat) : ∃ port : Nat,
    ∀ v, Touch (split m).2 u v → v ∈ [u-1,u+1,port] := by
  classical
  let port := if h : ∃ v, Touch (lifted m).2 u v then Classical.choose h else u
  refine ⟨port,?_⟩
  intro v hv
  obtain ⟨r,hr,eq⟩ := hv
  rcases List.mem_append.mp hr with real | wire
  · have found : ∃ v, Touch (lifted m).2 u v := ⟨v,r,real,eq⟩
    have same := one_external ⟨r,real,eq⟩ (Classical.choose_spec found)
    have value : port = Classical.choose found := dite_eq_left found
    rw [same,← value]
    simp
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp wire
    have jump := (wire_nodes hp).2.2
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    have order : (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1) := edge_orientation eq
    rcases order with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

private theorem edge_repeat (a b : Nat) : edge (edge a b).1 (edge a b).2 = edge a b := by
  unfold edge
  split <;> simp_all [Nat.le_of_lt]

theorem contact_bipartite {m : Model} {u v : Nat} (h : Touch (split m).2 u v) : u%2 ≠ v%2 := by
  obtain ⟨r,hr,eq⟩ := h
  rcases List.mem_append.mp hr with real | wire
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp real
    have parity (x y : Nat) (h : edge x y = edge (atCopy m q.1.1.1 (2*q.2)) (atCopy m q.1.1.2 (2*q.2+1))) :
        x%2 ≠ y%2 := by
      have l := even_copy m q.1.1.1 (2*q.2)
      have r := even_copy m q.1.1.2 (2*q.2+1)
      rcases edge_orientation h with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
    exact parity u v (eq.trans (edge_repeat ..))
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp wire
    have adjacent := (wire_nodes hp).2.2
    have order : (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1) := edge_orientation eq
    rcases order with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

theorem wire_home {m : Model} {w : Nat × Nat} (h : w ∈ wires m) :
    w.1 / span m = w.2 / span m := by
  obtain ⟨v,_,i,hi,a,b⟩ := wire_slots h
  rw [a,b,copy_div (by omega : i < span m),copy_div hi]

theorem moved_away {m : Model} {r : Coupling × Nat} (h : r ∈ m.2.zipIdx)
    (different : r.1.1.1 ≠ r.1.1.2) :
    (movedBond m r).1.1 / span m ≠ (movedBond m r).1.2 / span m := by
  obtain ⟨_,_,l,r'⟩ := port_slots h
  unfold movedBond edge
  split
  · change atCopy m r.1.1.1 (2*r.2)/span m ≠ atCopy m r.1.1.2 (2*r.2+1)/span m
    simpa only [copy_div l,copy_div r'] using different
  · change atCopy m r.1.1.2 (2*r.2+1)/span m ≠ atCopy m r.1.1.1 (2*r.2)/span m
    simpa only [copy_div l,copy_div r'] using different.symm

private theorem moved_bond_key_inj {m : Model} {p q : Coupling × Nat} (hp : p ∈ m.2.zipIdx)
    (hq : q ∈ m.2.zipIdx) (same : (movedBond m p).1 = (movedBond m q).1) : p = q := by
  exact port_indices hp hq (.inl rfl) (.inl (congrArg Prod.fst same))

theorem wires_unique (m : Model) : (wires m).Nodup := by
  rw [wires,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro v _
    apply List.nodup_range.map
    intro i j eq
    have first : atCopy m v i = atCopy m v j := congrArg Prod.fst eq
    exact Nat.add_left_cancel first
  · apply (List.nodup_eraseDups _).imp
    intro u v apart
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,same⟩ := List.mem_map.mp hq
    have mu : i < span m := (List.mem_range.mp hi).trans_le (Nat.sub_le ..)
    have mv : j < span m := (List.mem_range.mp hj).trans_le (Nat.sub_le ..)
    have first : atCopy m v j = atCopy m u i := congrArg Prod.fst same
    exact apart ((copy_div mu).symm.trans (first ▸ copy_div mv))

theorem split_bond_keys_unique {m : Model} (proper : ∀ r ∈ m.2, r.1.1 ≠ r.1.2) :
    ((split m).2.map Prod.fst).Nodup := by
  change (((m.2.zipIdx.map (movedBond m)) ++ glueBonds (strength m) (wires m)).map Prod.fst).Nodup
  rw [List.map_append,List.nodup_append]
  have zip : m.2.zipIdx.Nodup := (List.nodup_zipIdx_map_snd m.2).of_map Prod.snd
  refine ⟨?_,?_,?_⟩
  · rw [List.map_map]
    exact (List.nodup_map_iff_inj_on zip).mpr (fun _ hp _ hq h => moved_bond_key_inj hp hq h)
  · have kept : ((glueBonds (strength m) (wires m)).map Prod.fst) = wires m := by
      simp only [glueBonds,List.map_map,show (Prod.fst ∘ fun p : Key => (p,-2*strength m)) = id from rfl,List.map_id]
    rw [kept]
    exact wires_unique m
  · intro e he f hg same
    obtain ⟨r,hr,out⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨r,hr,out'⟩ := List.mem_map.mp hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    have different := moved_away hp (proper _ (List.fst_mem_of_mem_zipIdx hp))
    have equal := wire_home hw
    change w = f at out'
    rw [out',← same,← out] at equal
    exact different equal

theorem split_bond_sorted {m : Model} {r : Coupling} (hr : r ∈ (split m).2) : r.1.1 < r.1.2 := by
  rcases List.mem_append.mp hr with real | wire
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp real
    exact (moved_nodes hp).2.2
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp wire
    have adj := (wire_nodes hp).2.2
    dsimp only
    omega

theorem split_edge_weights {m : Model} (proper : ∀ r ∈ m.2, r.1.1 ≠ r.1.2)
    {a b : Coupling} (ha : a ∈ (split m).2) (hb : b ∈ (split m).2)
    (same : edge a.1.1 a.1.2 = edge b.1.1 b.1.2) : a.2 = b.2 := by
  have away {r : Coupling} (hr : r ∈ (lifted m).2) : r.1.1/span m ≠ r.1.2/span m := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact moved_away hp (proper _ (List.fst_mem_of_mem_zipIdx hp))
  have stays {r : Coupling} (hr : r ∈ glueBonds (strength m) (wires m)) : r.1.1/span m = r.1.2/span m := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact wire_home hp
  rcases List.mem_append.mp ha with ea | wa <;> rcases List.mem_append.mp hb with eb | wb
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ea
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp eb
    have hit := moved_bond_key_inj hp hq ((edge_repeat ..).symm.trans (same.trans (edge_repeat ..)))
    rw [hit]
  · have conflict : a.1.1/span m = a.1.2/span m := by
      rcases edge_orientation same with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y]
      · exact stays wb
      · exact (stays wb).symm
    exact (away ea conflict).elim
  · have conflict : b.1.1/span m = b.1.2/span m := by
      rcases edge_orientation same.symm with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y]
      · exact stays wa
      · exact (stays wa).symm
    exact (away eb conflict).elim
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp wa
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp wb
    rfl

#print axioms output_exact
#print axioms output_pure
#print axioms contact_three
#print axioms contact_bipartite
#print axioms split_edge_weights
#print axioms split_bond_keys_unique
#print axioms split_bond_sorted

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
