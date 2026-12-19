import ResidualNAEQuadraticCliqueDensePairsSoftShape

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Recover

set_option maxHeartbeats 5200000

private theorem absence_small (es : List Coupling) {x y : Nat} (small : x < 32 ∨ y < 32) :
    keySum (es.map sourceRow) (edge x y) = 0 := by
  apply key_sum_none
  rintro p member same
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
  have l : 32 ≤ (sourceRow r).1.1 := by simp only [sourceRow,anchor]; omega
  have h : 32 ≤ (sourceRow r).1.2 := by simp only [sourceRow,anchor]; omega
  rw [same] at l h
  unfold edge at l h
  by_cases order : x ≤ y <;> simp only [order,↓reduceIte] at l h <;> omega

theorem above_order_floor (e : Energy) {x y : Nat} (apart : x/2 ≠ y/2)
    (hx : x ∈ liveNames (pad e).2) (hy : y ∈ liveNames (pad e).2) :
    |TwoClasses.lookupWeight (pad e).2 x y| < 2 * magnitude (Budget.normalize e).2 := by
  have old := padded_weight (Fixed.normalize_canonical e)
    (show x ≠ y from fun eq => apart (congrArg (· / 2) eq))
    (DensePairs.pad_live.mp (live_eq.mp hx)) (DensePairs.pad_live.mp (live_eq.mp hy))
  have bound := cross_weight_separated (Budget.normalize e).2 x y
  change TwoClasses.lookupWeight (DensePairs.pad e).2 x y = _ at old
  rw [ite_eq_right apart] at old
  rw [weight_eq e (fun eq => apart (congrArg (· / 2) eq)),ite_eq_right (fun found => apart found.1),old]
  exact abs_lt.mpr bound.2

theorem reserve_weight (e : Energy) {x y : Nat} (apart : x/2 ≠ y/2)
    (hx : x ∈ liveNames (pad e).2) (hy : y ∈ liveNames (pad e).2)
    (closeToReserve : x < 32 ∨ y < 32) :
    |TwoClasses.lookupWeight (pad e).2 x y| = magnitude (Budget.normalize e).2 := by
  have off : x ≠ y := fun eq => apart (congrArg (· / 2) eq)
  have old := padded_weight (Fixed.normalize_canonical e) off
    (DensePairs.pad_live.mp (live_eq.mp hx)) (DensePairs.pad_live.mp (live_eq.mp hy))
  change TwoClasses.lookupWeight (DensePairs.pad e).2 x y = _ at old
  rw [ite_eq_right apart,absence_small _ closeToReserve,add_zero] at old
  rw [weight_eq e off,ite_eq_right (fun h => apart h.1),old]
  unfold neutralWeight bandWeight
  have nonneg := (magnitude_positive (Budget.normalize e).2).le
  split <;> split <;> simp [abs_of_nonneg nonneg]

theorem every_edge_bound (e : Energy) {r : Coupling} (seen : r ∈ (pad e).2) :
    (r.2.natAbs : Int) ≤ strength (Budget.normalize e).2 := by
  have canon : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _
  have order := (canon.2 r seen).1
  have key : edge r.1.1 r.1.2 = r.1 := by simp [edge,order.le]
  have present := Recover.find_key (key := Prod.fst) canon.1 seen
  have w : TwoClasses.lookupWeight (pad e).2 r.1.1 r.1.2 = r.2 := by
    simp [TwoClasses.lookupWeight,key,present]
  by_cases same : r.1.1/2 = r.1.2/2
  · have own := DensePairs.pad_live.mp (live_eq.mp (Iteration.live_hit.mpr ⟨r,seen,Or.inl rfl⟩))
    rw [weight_eq e order.ne,ite_eq_left ⟨same,own⟩] at w
    have p : 0 ≤ strength (Budget.normalize e).2 := by
      unfold strength
      have h := magnitude_positive (Budget.normalize e).2
      omega
    rw [← w,Int.natAbs_neg,Int.natAbs_of_nonneg p]
  · have small := above_order_floor e same
      (Iteration.live_hit.mpr ⟨r,seen,Or.inl rfl⟩) (Iteration.live_hit.mpr ⟨r,seen,Or.inr rfl⟩)
    rw [w,← Int.natCast_natAbs] at small
    unfold strength
    have p := magnitude_positive (Budget.normalize e).2
    omega

theorem edge_mass_subset {as bs : List Coupling} (nd : as.Nodup) (sub : as ⊆ bs) :
    Budget.edgeMass as ≤ Budget.edgeMass bs := by
  obtain ⟨rs,h₁,h₂⟩ := List.subperm_iff.mp (nd.subperm sub)
  change ((as.map (fun r => r.2.natAbs)).sum) ≤ (bs.map (fun r => r.2.natAbs)).sum
  rw [← (h₁.map (fun r => r.2.natAbs)).sum_eq]
  exact List.Sublist.sum_le_sum (h₂.map _) (fun _ _ => Nat.zero_le _)

private theorem reserve_live (e : Energy) {x : Nat} (bound : x < 32) : x ∈ liveNames (pad e).2 := by
  apply live_eq.mpr
  apply DensePairs.pad_live.mpr
  exact List.mem_append_left _ (List.mem_range.mpr (by omega : x/2 < 16))

private theorem neighbor_edge (e : Energy) {x y : Nat} (hx : x ∈ liveNames (pad e).2)
    (hy : y ∈ liveNames (pad e).2) (off : x ≠ y) :
    (edge x y,TwoClasses.lookupWeight (pad e).2 x y) ∈ Dominance.incident x (pad e).2 := by
  have ownX := DensePairs.pad_live.mp (live_eq.mp hx)
  have ownY := DensePairs.pad_live.mp (live_eq.mp hy)
  have nonzero := (sign_support e off).1.mpr (by
    intro zero
    have hit := pad_complete off ownX ownY
    rw [zero] at hit
    exact ((Fixed.normalize_canonical _).2 _ hit).2 rfl)
  apply List.mem_filter.mpr
  refine ⟨lookup_present nonzero,?_⟩
  unfold edge
  split <;> simp [touches,off,Ne.symm off]

private theorem opposite_exists (x : Nat) : ∃ y, y ≠ x ∧ y/2 = x/2 := by
  by_cases z : x%2 = 0
  · exact ⟨x+1,by omega,by omega⟩
  · exact ⟨x-1,by omega,by omega⟩

private theorem owner_count (x : Nat) :
    30 ≤ ((List.range 32).filter (fun y => y/2 != x/2)).length := by
  let off := fun y => y/2 != x/2
  change 30 ≤ ((List.range 32).filter off).length
  have raw : (List.range 32).length = ((List.range 32).filter off).length +
      ((List.range 32).filter (!off ·)).length := List.length_eq_length_filter_add off
  have h : 32 = ((List.range 32).filter off).length + ((List.range 32).filter (!off ·)).length :=
    List.length_range.symm.trans raw
  have few : ((List.range 32).filter (!off ·)).length ≤ [anchor (x/2),mate (x/2)].length := by
    apply ((List.nodup_range).sublist List.filter_sublist).length_le_of_subset
    intro y hy
    have same : y/2 = x/2 := by
      have t := (List.mem_filter.mp hy).2
      simpa [off] using t
    rcases point_cases y with a | b
    · exact List.mem_cons.mpr (.inl (a.trans (congrArg anchor same)))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (b.trans (congrArg mate same))))
  simp only [List.length_cons,List.length_nil] at few
  omega

private theorem length_const_mass (rs : List Coupling) (k : Nat) (h : ∀ r ∈ rs, r.2.natAbs = k) :
    Budget.edgeMass rs = rs.length * k := by
  unfold Budget.edgeMass
  rw [List.map_congr_left (fun r hr => h r hr)]
  simp

theorem incident_mass (e : Energy) {x : Nat} (live : x ∈ liveNames (pad e).2) :
    39 * (magnitude (Budget.normalize e).2).natAbs ≤ Budget.edgeMass (Dominance.incident x (pad e).2) := by
  let k := magnitude (Budget.normalize e).2
  let near := (List.range 32).filter (fun y => y/2 != x/2)
  let row := fun y => (edge x y,TwoClasses.lookupWeight (pad e).2 x y)
  obtain ⟨y,yx,own⟩ := opposite_exists x
  have oppositeLive : y ∈ liveNames (pad e).2 := by
    apply live_eq.mpr
    apply DensePairs.pad_live.mpr
    rw [own]
    exact DensePairs.pad_live.mp (live_eq.mp live)
  have together : (row y).2 = -strength (Budget.normalize e).2 := by
    change TwoClasses.lookupWeight (pad e).2 x y = _
    have inside := DensePairs.pad_live.mp (live_eq.mp live)
    rw [weight_eq e yx.symm,ite_eq_left ⟨own.symm,inside⟩]
  have one (v : Nat) (seen : v ∈ near) : v < 32 ∧ x/2 ≠ v/2 := by
    obtain ⟨range,other⟩ := List.mem_filter.mp seen
    exact ⟨List.mem_range.mp range,(bne_iff_ne.mp other).symm⟩
  have mapInject : Function.Injective row := by
    intro u v eq
    rcases (DensePairs.edge_matches x u x v).mp (congrArg Prod.fst eq) with same | swap
    · exact same.2
    · exact swap.2.trans swap.1
  have nd : (row y :: near.map row).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,((List.nodup_range).sublist List.filter_sublist).map mapInject⟩
    intro hit
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    exact (one v hv).2 (by rw [mapInject eq,own])
  have cover : row y :: near.map row ⊆ Dominance.incident x (pad e).2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | later
    · exact neighbor_edge e live oppositeLive yx.symm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp later
      have data := one v hv
      exact neighbor_edge e live (reserve_live e data.1) (fun eq => data.2 (congrArg (· / 2) eq))
  have values : ∀ r ∈ near.map row, r.2.natAbs = k.natAbs := by
    intro r hr
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp hr
    have data := one v used
    have h := reserve_weight e data.2 live (reserve_live e data.1) (.inr data.1)
    change |(row v).2| = k at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast (h.trans (Int.natAbs_of_nonneg (magnitude_positive _).le).symm)
  have total := edge_mass_subset nd cover
  have extra := length_const_mass (near.map row) k.natAbs values
  rw [List.length_map] at extra
  change (row y).2.natAbs + Budget.edgeMass (near.map row) ≤ _ at total
  have lockMass : (strength (Budget.normalize e).2).natAbs = 9*k.natAbs := by
    change ((9 : Int)*k).natAbs = _
    exact Int.natAbs_mul 9 k
  rw [together,Int.natAbs_neg,lockMass,extra] at total
  have enough : 30 ≤ near.length := owner_count x
  have prod := Nat.mul_le_mul_right k.natAbs enough
  omega

theorem dominance_refuses (e : Energy) : Dominance.pick (pad e).2 = none := by
  cases found : Dominance.pick (pad e).2 with
  | none => rfl
  | some c =>
    obtain ⟨v,r⟩ := c
    obtain ⟨live,seen,_,endbound⟩ := Dominance.pick_sound found
    have large := incident_mass e live
    have weight := every_edge_bound e seen
    have pos := magnitude_positive (Budget.normalize e).2
    have norm : (((magnitude (Budget.normalize e).2).natAbs : Nat) : Int) =
        magnitude (Budget.normalize e).2 := Int.natAbs_of_nonneg pos.le
    have large' : 39 * ((magnitude (Budget.normalize e).2).natAbs : Int) ≤
        (Budget.edgeMass (Dominance.incident v (pad e).2) : Int) := by exact_mod_cast large
    have endbound' : (Budget.edgeMass (Dominance.incident v (pad e).2) : Int) ≤ 2*(r.2.natAbs : Int) := by
      exact_mod_cast endbound
    rw [norm] at large'
    unfold strength at weight
    omega

theorem floor_is_mass {xs : List Coupling} (sorted : ∀ r ∈ xs, r.1.1 < r.1.2) :
    Budget.floor xs = -(Budget.edgeMass xs : Int) := by
  induction xs with
  | nil => simp [Budget.floor,Budget.edgeMass]
  | cons r rs ih =>
    have head := sorted r List.mem_cons_self
    have tail := ih (fun r h => sorted r (List.mem_cons_of_mem _ h))
    simp only [Budget.floor,Budget.edgeMass,List.map_cons,List.sum_cons,Int.natCast_add,
      Budget.edgeFloor,beq_iff_eq,head.ne,↓reduceIte] at tail ⊢
    rw [tail]
    ring

private theorem mass_incident (xs : List Coupling) (v : Nat) :
    Budget.edgeMass (Dominance.incident v xs) =
      (xs.map fun r => if touches v r then r.2.natAbs else 0).sum := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change Budget.edgeMass ((r::rs).filter (touches v)) = _
    cases h : touches v r <;> simp [Budget.edgeMass,h,Dominance.incident] at ih ⊢ <;> rw [ih]

private theorem single_mass {vs : List Nat} (nd : vs.Nodup) {v : Nat} (live : v ∈ vs) (w : Nat) :
    (vs.map (fun x => if x = v then w else 0)).sum = w := by
  induction vs with
  | nil => simp at live
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : x = v
    · subst x
      have empty : (xs.map fun x => if x = v then w else 0) = xs.map (fun _ => (0 : Nat)) := by
        apply List.map_congr_left
        intro x hx
        have off : x ≠ v := fun e => fresh (e ▸ hx)
        simp [off]
      simp [empty]
    · simp [h,ih tail ((List.mem_cons.mp live).resolve_left (Ne.symm h))]

private theorem double_incident (xs : List Coupling) (vs : List Nat) (nd : vs.Nodup)
    (covers : ∀ r ∈ xs, r.1.1 ∈ vs ∧ r.1.2 ∈ vs ∧ r.1.1 ≠ r.1.2) :
    (vs.map fun v => Budget.edgeMass (Dominance.incident v xs)).sum = 2*Budget.edgeMass xs := by
  induction xs with
  | nil =>
    have empty : (vs.map fun v => Budget.edgeMass (Dominance.incident v [])).sum = 0 := by
      simp [Dominance.incident,Budget.edgeMass]
    simpa [Budget.edgeMass] using empty
  | cons r rs ih =>
    obtain ⟨u,v,off⟩ := covers r List.mem_cons_self
    have head (x : Nat) : Budget.edgeMass (Dominance.incident x (r::rs)) =
        (if touches x r then r.2.natAbs else 0) + Budget.edgeMass (Dominance.incident x rs) := by
      simp only [mass_incident,List.map_cons,List.sum_cons]
    have add : (vs.map fun x => if touches x r then r.2.natAbs else 0) =
        (vs.map fun x => (if x = r.1.1 then r.2.natAbs else 0) +
          (if x = r.1.2 then r.2.natAbs else 0)) := by
      apply List.map_congr_left
      intro x _
      by_cases h : x = r.1.1 <;> by_cases k : x = r.1.2
      · exact False.elim (off (h.symm.trans k))
      · simp [touches,off,h]
      · simp [touches,off,off.symm,k]
      · simp [touches,off,h,k,Ne.symm h,Ne.symm k]
    have tail := ih (fun r hr => covers r (List.mem_cons_of_mem _ hr))
    rw [List.map_congr_left (fun x _ => head x),List.sum_map_add,add,List.sum_map_add,
      single_mass nd u,single_mass nd v,tail]
    simp only [Budget.edgeMass,List.map_cons,List.sum_cons]
    omega

private def copies (vs : List Nat) : List Nat := vs.flatMap (fun v => [anchor v,mate v])

private theorem copies_length (vs : List Nat) : (copies vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [copies,show ((vs.flatMap fun v => [anchor v,mate v]).length) = _ from ih]; omega

private theorem copies_member (vs : List Nat) (x : Nat) : x ∈ copies vs ↔ x/2 ∈ vs := by
  constructor
  · intro seen
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> simpa
  · intro present
    refine List.mem_flatMap.mpr ⟨x/2,present,?_⟩
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using point_cases x

private theorem copies_nodup {vs : List Nat} (nd : vs.Nodup) : (copies vs).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => by simp,?_⟩
  apply List.Pairwise.imp_of_mem _ nd
  intro u v _ _ off
  apply List.disjoint_left.mpr
  intro x left right
  have a := (copies_member [u] x).mp (by simpa [copies] using left)
  have b := (copies_member [v] x).mp (by simpa [copies] using right)
  exact off ((List.mem_singleton.mp a).symm.trans (List.mem_singleton.mp b))

theorem live_count (e : Energy) : (liveNames (pad e).2).length = 2*(owners (Budget.normalize e).2).length := by
  let vs := owners (Budget.normalize e).2
  have perm : (liveNames (pad e).2).Perm (copies vs) := by
    apply (List.perm_ext_iff_of_nodup (Iteration.live_nodup _) (copies_nodup (owners_nodup _))).mpr
    intro x
    exact live_eq.trans (DensePairs.pad_live.trans (copies_member _ _).symm)
  exact perm.length_eq.trans (copies_length vs)

theorem pad_mass_lower (e : Energy) :
    39 * (magnitude (Budget.normalize e).2).natAbs * (owners (Budget.normalize e).2).length ≤
      Budget.edgeMass (pad e).2 := by
  let xs := (pad e).2
  let k := (magnitude (Budget.normalize e).2).natAbs
  have clean : Fixed.Canonical xs := Fixed.normalize_canonical _
  have double := double_incident xs (liveNames xs) (Iteration.live_nodup _) (fun r used =>
    ⟨Iteration.live_hit.mpr ⟨r,used,Or.inl rfl⟩,Iteration.live_hit.mpr ⟨r,used,Or.inr rfl⟩,(clean.2 r used).1.ne⟩)
  have each : 39*k*(liveNames xs).length ≤ ((liveNames xs).map fun x => Budget.edgeMass (Dominance.incident x xs)).sum := by
    have add (vs : List Nat) (sub : vs ⊆ liveNames xs) :
        39*k*vs.length ≤ (vs.map fun x => Budget.edgeMass (Dominance.incident x xs)).sum := by
      induction vs with
      | nil => simp
      | cons v vs ih =>
        have head : 39*k ≤ Budget.edgeMass (Dominance.incident v xs) :=
          incident_mass e (sub List.mem_cons_self)
        have tail := ih (fun x used => sub (List.mem_cons_of_mem _ used))
        simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
        change 39*k*vs.length + 39*k ≤ Budget.edgeMass (Dominance.incident v xs) + _
        omega
    exact add _ (fun _ h => h)
  rw [double,show (liveNames xs).length = 2*(owners (Budget.normalize e).2).length from live_count e] at each
  rw [show 39*k*(2*(owners (Budget.normalize e).2).length) =
    2*(39*k*(owners (Budget.normalize e).2).length) by ring] at each
  change 39*k*(owners (Budget.normalize e).2).length ≤ Budget.edgeMass xs
  omega

theorem gap_after_third (e : Energy)
    (target : -((Budget.edgeMass (Budget.normalize e).2 : Nat) : Int) ≤ (Budget.normalize e).1)
    {charge : Nat} (bound : 3*charge ≤ 2*Budget.edgeMass (pad e).2) :
    2*strength (Budget.normalize e).2 ≤ (pad e).1 - Budget.floor (pad e).2 - (charge : Int) := by
  let c := Budget.normalize e
  let k := magnitude c.2
  let n := (owners c.2).length
  have width : 16 ≤ n := by simp [n,owners]
  have kp : 0 < k := magnitude_positive _
  have size : 39*k*(n : Int) ≤ (Budget.edgeMass (pad e).2 : Int) := by
    have size' : 39*(k.natAbs : Int)*(n : Int) ≤ (Budget.edgeMass (pad e).2 : Int) := by
      exact_mod_cast pad_mass_lower e
    rwa [Int.natAbs_of_nonneg kp.le] at size'
  have acc : 3*(charge : Int) ≤ 2*(Budget.edgeMass (pad e).2 : Int) := by exact_mod_cast bound
  have plenty : 16*k ≤ (n : Int)*k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast width) kp.le
  have key : k = 1 + (Budget.edgeMass c.2 : Int) := rfl
  have clean : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _
  rw [pad_target,floor_is_mass (fun r hr => (clean.2 r hr).1)]
  change 2*(9*k) ≤ c.1 - (9*k)*(n : Int) - (-((Budget.edgeMass (pad e).2 : Nat) : Int)) - charge
  change -((Budget.edgeMass c.2 : Nat) : Int) ≤ c.1 at target
  linarith only [size,acc,plenty,key,target,kp]

theorem no_budget_pins (e : Energy)
    (target : -((Budget.edgeMass (Budget.normalize e).2 : Nat) : Int) ≤ (Budget.normalize e).1) :
    Budget.pins (pad e) = [] := by
  have gap := gap_after_third e target (charge := 0) (by omega)
  unfold Budget.pins
  have empty : (pad e).2.filter (Budget.tightAt ((pad e).1-Budget.floor (pad e).2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r seen hit
    have test := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
    have w := every_edge_bound e seen
    omega
  change ((pad e).2.filter (Budget.tightAt ((pad e).1-Budget.floor (pad e).2))).map _ = []
  simp only [empty,List.map_nil]

#print axioms above_order_floor
#print axioms reserve_weight
#print axioms every_edge_bound
#print axioms incident_mass
#print axioms dominance_refuses
#print axioms pad_mass_lower
#print axioms gap_after_third
#print axioms no_budget_pins

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
