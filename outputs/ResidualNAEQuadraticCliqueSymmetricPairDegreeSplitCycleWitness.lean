import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitActivationPorts
import ResidualNAEQuadraticTwoSumForestSparseBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open ClassCounts

set_option maxHeartbeats 1800000

abbrev Site := Fin 4 × Nat

def arc (j : Fin 4) : Site × Site :=
  ([( (0,0),(2,1) ),( (0,2),(3,3) ),( (1,4),(2,5) ),( (1,6),(3,7) )] : List (Site × Site))[j.val]

def ringSites : List Site :=
  [(0,0),(0,1),(0,2),(3,3),(3,4),(3,5),(3,6),(3,7),
    (1,6),(1,5),(1,4),(2,5),(2,4),(2,3),(2,2),(2,1)]

def witnessSites : List Site := (0,3)::ringSites

def forward (a b : Site) : Bool :=
  ((a.1 == b.1) && (a.2+1 == b.2)) || (List.finRange 4).any (fun j => arc j == (a,b))

def linked (a b : Site) : Bool := forward a b || forward b a

def offset (xs : List Nat) (i : Nat) : Nat := 2*blockStart (items xs) i

def wireSite (xs : List Nat) (i : Nat) (a : Site) : Nat :=
  atCopy (fromPartition xs) (role i a.1) (offset xs i+a.2)

def keySite (xs : List Nat) (i : Nat) (a : Site) : Key := pairOf (wireSite xs i a)

def cycleKeys (xs : List Nat) (i : Nat) : List Key := ringSites.map (keySite xs i)

def blockKeys (xs : List Nat) (i : Nat) : List Key := witnessSites.map (keySite xs i)

theorem site_bound {a : Site} (h : a ∈ witnessSites) : a.2 < 8 := by
  have all : witnessSites.all (fun x => decide (x.2 < 8)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all a h)

theorem slot_bound {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a : Site}
    (small : a.2 < 8) : offset xs i+a.2 < span (fromPartition xs) := by
  have room := local_room xs hi
  unfold offset
  omega

theorem keySite_in {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a : Site} (h : a ∈ witnessSites) :
    keySite xs i a ∈ keys (fromPartition xs) := List.mem_map_of_mem
  (copy_named (role_member xs hi a.1) (slot_bound hi (site_bound h)))

private theorem site_injective {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a b : Site}
    (ha : a ∈ witnessSites) (hb : b ∈ witnessSites) (eq : wireSite xs i a = wireSite xs i b) : a = b := by
  have x := slot_bound hi (site_bound ha)
  have y := slot_bound hi (site_bound hb)
  have r := congrArg (· / span (fromPartition xs)) eq
  have s := congrArg (· % span (fromPartition xs)) eq
  change atCopy (fromPartition xs) (role i a.1) (offset xs i+a.2) / span (fromPartition xs) =
    atCopy (fromPartition xs) (role i b.1) (offset xs i+b.2) / span (fromPartition xs) at r
  change atCopy (fromPartition xs) (role i a.1) (offset xs i+a.2) % span (fromPartition xs) =
    atCopy (fromPartition xs) (role i b.1) (offset xs i+b.2) % span (fromPartition xs) at s
  rw [copy_div x,copy_div y] at r
  rw [copy_mod x,copy_mod y] at s
  exact Prod.ext (role_injective i r) (Nat.add_left_cancel s)

private theorem site_key_unique {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a b : Site}
    (ha : a ∈ witnessSites) (hb : b ∈ witnessSites) (eq : keySite xs i a = keySite xs i b) : a = b := by
  apply site_injective hi ha hb
  have left := congrArg Prod.fst eq
  change 2*wireSite xs i a = 2*wireSite xs i b at left
  omega

private theorem actual_arc (xs : List Nat) (i : Nat) (j : Fin 4) :
    (wireSite xs i (arc j).1,wireSite xs i (arc j).2) =
      (atCopy (fromPartition xs) (localPort i j).1.1 (2*(blockStart (items xs) i+j.val)),
       atCopy (fromPartition xs) (localPort i j).1.2 (2*(blockStart (items xs) i+j.val)+1)) := by
  fin_cases j <;> simp [arc,wireSite,role,localPort,localBonds,offset,valueVertex,plusVertex,minusVertex,Nat.mul_add]

private theorem arc_nonzero (i : Nat) (j : Fin 4) : (localPort i j).2 ≠ 0 := by
  fin_cases j <;> simp [localPort,localBonds]

private theorem consecutive_term {xs : List Nat} {i : Nat} (hi : i < (items xs).length)
    {a b : Site} (hb : b ∈ witnessSites)
    (same : a.1 = b.1) (next : a.2+1 = b.2) :
    ((wireSite xs i a,wireSite xs i b),-2*strength (fromPartition xs)) ∈ (split (fromPartition xs)).2 := by
  let m := fromPartition xs
  let n := offset xs i+a.2
  have low : n+1 < span m := by
    have y := slot_bound hi (site_bound hb)
    change offset xs i+b.2 < span m at y
    omega
  have coord : (wireSite xs i a,wireSite xs i b) = (atCopy m (role i a.1) n,atCopy m (role i a.1) (n+1)) := by
    apply Prod.ext
    · rfl
    · change atCopy m (role i b.1) (offset xs i+b.2) = atCopy m (role i a.1) (n+1)
      rw [← same,← next,Nat.add_assoc]
  have wiresUsed : (wireSite xs i a,wireSite xs i b) ∈ wires m := by
    rw [coord]
    exact List.mem_flatMap.mpr ⟨role i a.1,role_member xs hi a.1,
      List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩⟩
  exact List.mem_append_right _ (List.mem_map_of_mem wiresUsed)

private theorem arc_term {xs : List Nat} {i : Nat} (hi : i < (items xs).length) (j : Fin 4) :
    (edge (wireSite xs i (arc j).1) (wireSite xs i (arc j).2),(localPort i j).2) ∈ (split (fromPartition xs)).2 := by
  let site := (localPort i j,blockStart (items xs) i+j.val)
  have used : site ∈ (fromPartition xs).2.zipIdx := local_port_present xs hi j
  have present : movedBond (fromPartition xs) site ∈ (split (fromPartition xs)).2 :=
    List.mem_append_left _ (List.mem_map_of_mem used)
  have eq : movedBond (fromPartition xs) site =
      (edge (wireSite xs i (arc j).1) (wireSite xs i (arc j).2),(localPort i j).2) := by
    simpa only [movedBond,site] using congrArg (fun p : Key => (edge p.1 p.2,(localPort i j).2)) (actual_arc xs i j).symm
  rw [← eq]
  exact present

private theorem edge_idempotent (p q : Nat) : edge (edge p q).1 (edge p q).2 = edge p q := by
  unfold edge
  split <;> simp_all [Nat.le_of_lt]

private theorem forward_term {xs : List Nat} {i : Nat} (hi : i < (items xs).length)
    {a b : Site} (hb : b ∈ witnessSites) (h : forward a b = true) :
    ∃ r ∈ (split (fromPartition xs)).2, r.2 ≠ 0 ∧
      edge (wireSite xs i a) (wireSite xs i b) = edge r.1.1 r.1.2 := by
  unfold forward at h
  rcases Bool.or_eq_true_iff.mp h with straight | port
  · obtain ⟨r,p⟩ := Bool.and_eq_true_iff.mp straight
    refine ⟨((wireSite xs i a,wireSite xs i b),-2*strength (fromPartition xs)),
      consecutive_term hi hb (beq_iff_eq.mp r) (beq_iff_eq.mp p),?_,rfl⟩
    unfold strength
    omega
  · obtain ⟨j,_,eq⟩ := List.any_eq_true.mp port
    have shape := (beq_iff_eq.mp eq : arc j = (a,b))
    have left : (arc j).1 = a := congrArg Prod.fst shape
    have right : (arc j).2 = b := congrArg Prod.snd shape
    rw [← left,← right]
    exact ⟨_,arc_term hi j,arc_nonzero i j,(edge_idempotent ..).symm⟩

private theorem linked_term {xs : List Nat} {i : Nat} (hi : i < (items xs).length)
    {a b : Site} (ha : a ∈ witnessSites) (hb : b ∈ witnessSites) (h : linked a b = true) :
    ∃ r ∈ (split (fromPartition xs)).2, r.2 ≠ 0 ∧
      edge (wireSite xs i a) (wireSite xs i b) = edge r.1.1 r.1.2 := by
  rcases Bool.or_eq_true_iff.mp h with front | back
  · exact forward_term hi hb front
  · obtain ⟨r,hr,nz,eq⟩ := forward_term hi ha back
    exact ⟨r,hr,nz,(DensePairs.edge_matches ..).mpr (.inr ⟨rfl,rfl⟩) |>.trans eq⟩

theorem linked_actual {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a b : Site}
    (ha : a ∈ witnessSites) (hb : b ∈ witnessSites) (ne : a ≠ b) (h : linked a b = true) :
    TwoSum.Sparse.adjacency (output (fromPartition xs)).1.2 zeroLayout (keySite xs i a) (keySite xs i b) = true := by
  obtain ⟨r,hr,nz,edges⟩ := linked_term hi ha hb h
  have keyNe : keySite xs i b ≠ keySite xs i a := fun eq => ne (site_key_unique hi ha hb eq.symm)
  have copyNe : wireSite xs i a ≠ wireSite xs i b := fun eq => ne (site_injective hi ha hb eq)
  have actual := split_bias_realized (partition_proper xs) copyNe hr edges
  have bend : bias (output (fromPartition xs)).1.2 (keySite xs i a) (keySite xs i b) ≠ 0 := by
    change bias (compile (split (fromPartition xs))) (pairOf (wireSite xs i a)) (pairOf (wireSite xs i b)) ≠ 0
    rw [actual]
    omega
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr keyNe,bne_iff_ne.mpr bend⟩

private theorem ring_subset : ringSites ⊆ witnessSites := fun _ h => List.mem_cons_of_mem _ h

theorem block_keys_nodup {xs : List Nat} {i : Nat} (hi : i < (items xs).length) : (blockKeys xs i).Nodup :=
  (List.nodup_map_iff_inj_on (f := keySite xs i) (show witnessSites.Nodup by decide)).mpr
    (fun _ h _ h' eq => site_key_unique hi h h' eq)

theorem cycle_keys_nodup {xs : List Nat} {i : Nat} (hi : i < (items xs).length) : (cycleKeys xs i).Nodup := by
  exact (List.nodup_cons.mp (block_keys_nodup hi)).2

private theorem local_degree {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {p : Site}
    (hp : p ∈ witnessSites) {ss : List Site} (sub : ss ⊆ witnessSites) (nd : ss.Nodup) :
    (ss.filter (fun q => q != p && linked p q)).length ≤
      (TwoSum.Forest.neighbours (TwoSum.Sparse.adjacency (output (fromPartition xs)).1.2 zeroLayout)
        (ss.map (keySite xs i)) (keySite xs i p)).length := by
  let near := ss.filter fun q => q != p && linked p q
  have nodup : (near.map (keySite xs i)).Nodup :=
    (List.nodup_map_iff_inj_on (f := keySite xs i) (nd.filter _)).mpr (fun _ h _ h' eq =>
      site_key_unique hi (sub (List.filter_sublist.subset h)) (sub (List.filter_sublist.subset h')) eq)
  have lower := nodup.length_le_of_subset (l₂ := TwoSum.Forest.neighbours
    (TwoSum.Sparse.adjacency (output (fromPartition xs)).1.2 zeroLayout) (ss.map (keySite xs i)) (keySite xs i p)) (by
      intro q hq
      obtain ⟨b,hin,rfl⟩ := List.mem_map.mp hq
      obtain ⟨orig,mark⟩ := List.mem_filter.mp hin
      obtain ⟨ne,edge⟩ := Bool.and_eq_true_iff.mp mark
      have neq := bne_iff_ne.mp ne
      exact TwoSum.Forest.mem_neighbours.mpr ⟨List.mem_map_of_mem orig,
        fun eq => neq (site_key_unique hi (sub orig) hp eq),linked_actual hi hp (sub orig) neq.symm edge⟩)
  simpa only [List.length_map,near] using lower

theorem cycle_outside_forest {xs : List Nat} {i : Nat} (hi : i < (items xs).length) :
    ¬ TwoSum.Forest.HasForest (output (fromPartition xs)).1.2 (cycleKeys xs i) zeroLayout := by
  intro h
  obtain ⟨q,hq,tip⟩ := TwoSum.Forest.has_tip h (by simp [cycleKeys,ringSites])
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have finite : (ringSites.all fun p => decide (2 ≤ (ringSites.filter (fun q => q != p && linked p q)).length)) = true := by decide
  have low := (of_decide_eq_true (List.all_eq_true.mp finite p hp)).trans
    (local_degree hi (ring_subset hp) ring_subset (by decide))
  change 2 ≤ (TwoSum.Forest.neighbours _ (cycleKeys xs i) (keySite xs i p)).length at low
  change _ ≤ 1 at tip
  omega

theorem block_degree_three {xs : List Nat} {i : Nat} (hi : i < (items xs).length) :
    ¬ TwoSum.Sparse.BoundedDegree 2 (output (fromPartition xs)).1.2 (blockKeys xs i) zeroLayout := by
  intro degree
  let p : Site := (0,2)
  have h : p ∈ witnessSites := by decide
  have size : (witnessSites.filter (fun q => q != p && linked p q)).length = 3 := by decide
  have core : keySite xs i p ∈ blockKeys xs i := List.mem_map_of_mem h
  have low := local_degree hi h (fun _ h => h) (by decide : witnessSites.Nodup)
  have upper := degree _ core
  change (TwoSum.Match.neighbours (output (fromPartition xs)).1.2 zeroLayout (blockKeys xs i) (keySite xs i p)).length ≤ 2 at upper
  have eq : TwoSum.Forest.neighbours (TwoSum.Sparse.adjacency (output (fromPartition xs)).1.2 zeroLayout)
    (blockKeys xs i) (keySite xs i p) = TwoSum.Match.neighbours (output (fromPartition xs)).1.2 zeroLayout
      (blockKeys xs i) (keySite xs i p) := by
    unfold TwoSum.Forest.neighbours TwoSum.Match.neighbours TwoSum.Sparse.adjacency
    congr 1
    funext q
    cases (q != keySite xs i p) <;> rfl
  change _ ≤ (TwoSum.Forest.neighbours _ (blockKeys xs i) (keySite xs i p)).length at low
  rw [size,eq] at low
  exact (by omega : False)

#print axioms keySite_in
#print axioms linked_actual
#print axioms cycle_outside_forest
#print axioms block_degree_three

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
