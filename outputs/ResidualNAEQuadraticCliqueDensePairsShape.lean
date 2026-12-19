import ResidualNAEQuadraticCliqueDensePairsKeys

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

set_option maxHeartbeats 4900000

def point (v : Nat) (b : Bool) : Nat := if b then mate v else anchor v

def ownerKey (p : Key) : Key := edge (p.1/2) (p.2/2)

def neutralWeight (k : Int) (x y : Nat) : Int :=
  let w := bandWeight k (x/2) (y/2)
  if x%2 = y%2 then w else -w

@[simp] theorem anchor_owner (v : Nat) : anchor v / 2 = v := by unfold anchor; omega
@[simp] theorem mate_owner (v : Nat) : mate v / 2 = v := by unfold mate; omega
@[simp] theorem anchor_tag (v : Nat) : anchor v % 2 = 0 := by unfold anchor; omega
@[simp] theorem mate_tag (v : Nat) : mate v % 2 = 1 := by unfold mate; omega

@[simp] theorem anchor_eq_anchor {u v : Nat} : anchor u = anchor v ↔ u = v := by unfold anchor; omega
@[simp] theorem mate_eq_mate {u v : Nat} : mate u = mate v ↔ u = v := by unfold mate; omega
@[simp] theorem anchor_ne_mate (u v : Nat) : anchor u ≠ mate v := by unfold anchor mate; omega
@[simp] theorem mate_ne_anchor (u v : Nat) : mate u ≠ anchor v := Ne.symm (anchor_ne_mate v u)

theorem point_cases (x : Nat) : x = anchor (x/2) ∨ x = mate (x/2) := by
  unfold anchor mate
  omega

private theorem owner_edge (x y : Nat) : ownerKey (edge x y) = edge (x/2) (y/2) := by
  by_cases order : x ≤ y
  · rw [show edge x y = (x,y) by simp [edge,order]]
    rfl
  · rw [show edge x y = (y,x) by simp [edge,order]]
    exact edge_swap _ _

theorem owners_nodup (es : List Coupling) : (owners es).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_range,(Iteration.live_nodup _).map (fun _ _ h => by omega),?_⟩
  apply List.disjoint_left.mpr
  intro v old mapped
  obtain ⟨u,_,h⟩ := List.mem_map.mp mapped
  have below := List.mem_range.mp old
  omega

theorem pair_points {ns : List Nat} (nd : ns.Nodup) {p : Key} (seen : p ∈ pairs ns) :
    p.1 ∈ ns ∧ p.2 ∈ ns ∧ p.1 ≠ p.2 := by
  induction ns with
  | nil => simp [pairs,tails] at seen
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [pairs_cons,List.mem_append] at seen
    rcases seen with seen | seen
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp seen
      refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy,?_⟩
      intro eq
      change x = y at eq
      exact fresh (eq.symm ▸ hy)
    · obtain ⟨a,b,n⟩ := ih tail seen
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,n⟩

private theorem pair_found {ns : List Nat} {u v : Nat} (hu : u ∈ ns) (hv : v ∈ ns) (diff : u ≠ v) :
    ∃ p ∈ pairs ns, edge p.1 p.2 = edge u v := by
  induction ns with
  | nil => simp at hu
  | cons x xs ih =>
    rw [pairs_cons]
    rcases List.mem_cons.mp hu with rfl | tu
    · have tv := (List.mem_cons.mp hv).resolve_left diff.symm
      exact ⟨(u,v),List.mem_append_left _ (List.mem_map_of_mem tv),rfl⟩
    · rcases List.mem_cons.mp hv with rfl | tv
      · exact ⟨(v,u),List.mem_append_left _ (List.mem_map_of_mem tu),edge_swap _ _⟩
      · obtain ⟨p,hp,key⟩ := ih tu tv
        exact ⟨p,List.mem_append_right _ hp,key⟩

private theorem pair_keys_nodup {ns : List Nat} (nd : ns.Nodup) :
    ((pairs ns).map (fun p => edge p.1 p.2)).Nodup := by
  induction ns with
  | nil => simp [pairs,tails]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [pairs_cons,List.map_append,List.map_map]
    refine List.nodup_append'.mpr ⟨tail.map (fun u v h => ?_),ih tail,?_⟩
    · rcases (edge_matches x u x v).mp h with h | h
      · exact h.2
      · exact h.2.trans h.1
    · apply List.disjoint_left.mpr
      intro key before after
      obtain ⟨y,_,h⟩ := List.mem_map.mp before
      obtain ⟨p,hp,e⟩ := List.mem_map.mp after
      have mem := pair_points tail hp
      rcases (edge_matches x y p.1 p.2).mp (h.trans e.symm) with h | h
      · exact fresh (h.1.symm ▸ mem.1)
      · exact fresh (h.1.symm ▸ mem.2.1)

private theorem neutral_owner {k : Int} {p : Key} {r : Coupling} (seen : r ∈ neutralPair k p) :
    ownerKey r.1 = edge p.1 p.2 := by
  simp only [neutralPair,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl <;> simp [uniformRow,owner_edge]

private theorem band_swap (k : Int) (u v : Nat) :
    bandWeight k u v = bandWeight k v u := by simp [bandWeight,Bool.and_comm]

private theorem neutral_point {k : Int} {p : Key} {u v : Nat} (distinct : p.1 ≠ p.2) (b c : Bool) :
    keySum (neutralPair k p) (edge (point u b) (point v c)) =
      if edge p.1 p.2 = edge u v then neutralWeight k (point u b) (point v c) else 0 := by
  by_cases found : edge p.1 p.2 = edge u v
  · rw [ite_eq_left found]
    cases p with
    | mk l r =>
      rcases (edge_matches l r u v).mp found with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · cases b <;> cases c <;>
          simp [neutralPair,neutralWeight,keySum,uniformRow,point,edge_matches,distinct,Ne.symm distinct]
      · cases b <;> cases c <;>
          simp [neutralPair,neutralWeight,keySum,uniformRow,point,edge_matches,distinct,Ne.symm distinct,
            band_swap k r l]
  · rw [ite_eq_right found]
    apply key_sum_none
    intro r live matchKey
    have h : ownerKey r.1 = edge u v := by
      rw [matchKey,owner_edge]
      cases b <;> cases c <;> simp [point]
    exact found ((neutral_owner live).symm.trans h)

private theorem single_sum {α β : Type} [DecidableEq β] {ps : List α} {f : α → β}
    (nd : (ps.map f).Nodup) (key : β) (w : Int) :
    (ps.map (fun p => if f p = key then w else 0)).sum = if key ∈ ps.map f then w else 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : f p = key
    · subst key
      simp [ih tail,fresh]
    · simp [ih tail,h,Ne.symm h]

theorem neutral_key {ns : List Nat} (nd : ns.Nodup) (k : Int) (x y : Nat) :
    keySum (neutralRows k ns) (edge x y) =
      if edge (x/2) (y/2) ∈ (pairs ns).map (fun p => edge p.1 p.2) then neutralWeight k x y else 0 := by
  have per (p : Key) (h : p ∈ pairs ns) :
      keySum (neutralPair k p) (edge x y) =
        if edge p.1 p.2 = edge (x/2) (y/2) then neutralWeight k x y else 0 := by
    have apart := (pair_points nd h).2.2
    rcases point_cases x with eqX | eqX <;> rcases point_cases y with eqY | eqY
    · simpa [point,← eqX,← eqY] using (neutral_point (k := k) (u := x/2) (v := y/2) apart false false)
    · simpa [point,← eqX,← eqY] using (neutral_point (k := k) (u := x/2) (v := y/2) apart false true)
    · simpa [point,← eqX,← eqY] using (neutral_point (k := k) (u := x/2) (v := y/2) apart true false)
    · simpa [point,← eqX,← eqY] using (neutral_point (k := k) (u := x/2) (v := y/2) apart true true)
  have unfoldSum (ps : List Key) :
      keySum (ps.flatMap (neutralPair k)) (edge x y) =
        (ps.map fun p => keySum (neutralPair k p) (edge x y)).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.flatMap_cons,key_sum_append,List.map_cons,List.sum_cons,ih]
  rw [neutralRows,unfoldSum,List.map_congr_left per]
  exact single_sum (pair_keys_nodup nd) _ _

private theorem source_same_owner (es : List Coupling) {x y : Nat} (off : x ≠ y) (h : x/2 = y/2) :
    keySum (es.map sourceRow) (edge x y) = 0 := by
  apply key_sum_none
  rintro _ member
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
  intro eq
  have first := congrArg (fun p : Key => p.1%2) eq
  have second := congrArg (fun p : Key => p.2%2) eq
  by_cases hx : x ≤ y
  · have p : 0 = x%2 := by simpa only [sourceRow,edge,hx,↓reduceIte,anchor_tag] using first
    have q : 0 = y%2 := by simpa only [sourceRow,edge,hx,↓reduceIte,anchor_tag] using second
    omega
  · have p : 0 = y%2 := by simpa only [sourceRow,edge,hx,↓reduceIte,anchor_tag] using first
    have q : 0 = x%2 := by simpa only [sourceRow,edge,hx,↓reduceIte,anchor_tag] using second
    omega

theorem lock_key {ns : List Nat} (nd : ns.Nodup) (m : Int) {x y : Nat} (xy : x < y) :
    keySum (ns.map (lockRow m)) (x,y) =
      if x/2 = y/2 ∧ x/2 ∈ ns then -m else 0 := by
  have matchLock (p : Nat) : (lockRow m p).1 = (x,y) ↔ x/2 = y/2 ∧ p = x/2 := by
    simp only [lockRow,anchor,mate,Prod.mk.injEq]
    omega
  simp only [keySum,List.map_map]
  change (ns.map (fun p => if (lockRow m p).1 = (x,y) then -m else 0)).sum = _
  simp only [matchLock]
  by_cases same : x/2 = y/2
  · simp only [same,true_and]
    simpa using single_sum (f := id) (by simpa using nd) (y/2) (-m)
  · simp [same]

theorem raw_ordered {e : Energy} (canon : Fixed.Canonical e.2) :
    ∀ r ∈ (raw e).2, r.1.1 < r.1.2 := by
  intro r seen
  rcases List.mem_append.mp seen with a | h
  · rcases List.mem_append.mp a with a | b
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp a
      have lt := (canon.2 t ht).1
      simp [sourceRow,anchor]; omega
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp b
      simp [lockRow,anchor,mate]
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    have apart := (pair_points (owners_nodup _) hp).2.2
    have sorted (x y : Nat) (off : x ≠ y) : (edge x y).1 < (edge x y).2 := by
      unfold edge
      split <;> simp <;> omega
    simp only [neutralPair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      apply sorted <;> simp_all

theorem padded_key_ordered {e : Energy} (canon : Fixed.Canonical e.2) {x y : Nat} (xy : x < y)
    (hx : x/2 ∈ owners e.2) (hy : y/2 ∈ owners e.2) :
    TwoClasses.lookupWeight (Budget.normalize (raw e)).2 x y =
      if x/2 = y/2 then -lockWeight e.2
      else neutralWeight (magnitude e.2) x y + keySum (e.2.map sourceRow) (x,y) := by
  rw [normalized_key (raw_ordered canon) xy]
  simp only [raw,key_sum_append]
  rw [lock_key (owners_nodup e.2) _ xy]
  have key : edge x y = (x,y) := by simp [edge,xy.le]
  rw [← key,neutral_key (owners_nodup _)]
  by_cases same : x/2 = y/2
  · have miss : edge (x/2) (y/2) ∉ (pairs (owners e.2)).map (fun p => edge p.1 p.2) := by
      intro seen
      obtain ⟨p,used,key⟩ := List.mem_map.mp seen
      have row := (pair_points (owners_nodup _) used).2.2
      rcases (edge_matches ..).mp key with h | h <;> omega
    rw [ite_eq_right miss]
    simp [same,hy,source_same_owner e.2 xy.ne same]
  · obtain ⟨p,found,hp⟩ := pair_found hx hy same
    have own : edge (x/2) (y/2) ∈ (pairs (owners e.2)).map (fun p => edge p.1 p.2) :=
      List.mem_map.mpr ⟨p,found,hp⟩
    simp [same,own,key,add_comm]

#print axioms neutral_key
#print axioms padded_key_ordered

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
