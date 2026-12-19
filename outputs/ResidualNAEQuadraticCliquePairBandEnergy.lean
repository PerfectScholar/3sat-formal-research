import ResidualNAEQuadraticCliqueDensePairsSoftRetractionEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Iteration (Feasible)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand)

set_option maxHeartbeats 2300000

def endpoints (ps : List Key) : List Nat := ps.flatMap (fun p => [p.1,p.2])

def linkRows (w : Int) (p q : Key) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow (-w) (p.1,q.2),
    uniformRow (-w) (p.2,q.1),uniformRow w (p.2,q.2)]

def bandWeight (k : Int) (bs : List Key) (p q : Key) : Int :=
  if bs.contains p && bs.contains q then -k else k

def crossRows (k : Int) (ps bs : List Key) : List Coupling :=
  (pairs ps).flatMap (fun pq => linkRows (bandWeight k bs pq.1 pq.2) pq.1 pq.2)

def scaffold (k : Int) (ps bs : List Key) : List Coupling :=
  (ps.map (uniformRow (-9*k))) ++ crossRows k ps bs

private def difference (a : Nat → Bool) (p : Key) : Int :=
  (if a p.1 then 1 else 0) - (if a p.2 then 1 else 0)

private def spinSum (a : Nat → Bool) (ps : List Key) : Int := (ps.map (difference a)).sum

private def defectCount (a : Nat → Bool) (ps : List Key) : Nat :=
  ps.countP (fun p => a p.1 != a p.2)

private theorem append_cost (a : Nat → Bool) (xs ys : List Coupling) :
    energyCost a (xs ++ ys) = energyCost a xs + energyCost a ys := by
  simp [energyCost]

private theorem difference_spin (a : Nat → Bool) (p : Key) :
    spin (a p.1) - spin (a p.2) = 2*(difference a p : ℚ) := by
  cases h : a p.1 <;> cases g : a p.2 <;> norm_num [spin,difference,h,g]

theorem link_cost (a : Nat → Bool) (w : Int) (p q : Key) :
    energyCost a (linkRows w p q) =
      (w : ℚ)*(spin (a p.1) - spin (a p.2))*(spin (a q.1) - spin (a q.2)) := by
  simp only [linkRows,energyCost,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    uniformRow,couplingCost,edge_value,Int.cast_neg]
  ring

private theorem abs_sum (a : Nat → Bool) (ps : List Key) : |spinSum a ps| ≤ (defectCount a ps : Int) := by
  induction ps with
  | nil => simp [spinSum,defectCount]
  | cons p ps ih =>
    have head : |difference a p| = if a p.1 != a p.2 then 1 else 0 := by
      cases h : a p.1 <;> cases g : a p.2 <;> norm_num [difference,h,g]
    have le := (abs_add_le (difference a p) (spinSum a ps)).trans (add_le_add (le_refl _) ih)
    rw [head] at le
    cases h : a p.1 != a p.2 <;> simpa [spinSum,defectCount,h,add_comm] using le

private theorem squares (a : Nat → Bool) (ps : List Key) :
    (ps.map (fun p => (difference a p : ℚ)^2)).sum = (defectCount a ps : ℚ) := by
  induction ps with
  | nil => simp [defectCount]
  | cons p ps ih =>
    have head : (difference a p : ℚ)^2 = if a p.1 != a p.2 then 1 else 0 := by
      cases h : a p.1 <;> cases g : a p.2 <;> norm_num [difference,h,g]
    simp only [List.map_cons,List.sum_cons,head,ih]
    cases h : a p.1 != a p.2 <;> simp [defectCount,h,add_comm]

private theorem sum_split (a : Nat → Bool) (test : Key → Bool) (ps : List Key) :
    spinSum a ps = spinSum a (ps.filter test) + spinSum a (ps.filter (fun p => !test p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : test p <;> simp [spinSum,h] at ih ⊢ <;> omega

private theorem defects_split (a : Nat → Bool) (test : Key → Bool) (ps : List Key) :
    defectCount a ps = defectCount a (ps.filter test) + defectCount a (ps.filter (fun p => !test p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : test p <;> cases j : a p.1 != a p.2 <;>
      simp [defectCount,h,j] at ih ⊢ <;> omega

private theorem mask_sum (f : Key → ℚ) (test : Key → Bool) (ps : List Key) :
    (ps.map (fun p => if test p then f p else 0)).sum = ((ps.filter test).map f).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : test p <;> simp [h,ih]

private theorem cross_cost (a : Nat → Bool) (k : Int) (ps bs : List Key) :
    energyCost a (crossRows k ps bs) = 2*(k : ℚ) *
      ((spinSum a ps : ℚ)^2 - 2*(spinSum a (ps.filter bs.contains) : ℚ)^2 -
        (defectCount a ps : ℚ) + 2*(defectCount a (ps.filter bs.contains) : ℚ)) := by
  let f : Key → ℚ := fun p => difference a p
  let g : Key → ℚ := fun p => if bs.contains p then f p else 0
  have link (p q : Key) : energyCost a (linkRows (bandWeight k bs p q) p q) =
      4*(k : ℚ)*(f p*f q - 2*g p*g q) := by
    rw [link_cost,difference_spin,difference_spin]
    by_cases h : p ∈ bs <;> by_cases j : q ∈ bs <;>
      simp [f,g,bandWeight,h,j] <;> ring
  have across (qs : List (Key × Key)) :
      energyCost a (qs.flatMap (fun pq => linkRows (bandWeight k bs pq.1 pq.2) pq.1 pq.2)) =
        4*(k : ℚ)*((qs.map fun pq => f pq.1*f pq.2).sum - 2*(qs.map fun pq => g pq.1*g pq.2).sum) := by
    induction qs with
    | nil => norm_num [energyCost]
    | cons p ps ih =>
      simp only [List.flatMap_cons,append_cost,List.map_cons,List.sum_cons,link,ih]
      ring
  have sumReal (xs : List Key) : (xs.map f).sum = (spinSum a xs : ℚ) := by
    simp [f,spinSum,Function.comp_def]
  have sumG : (ps.map g).sum = (spinSum a (ps.filter bs.contains) : ℚ) :=
    (mask_sum f bs.contains ps).trans (sumReal _)
  have squareG : (ps.map (fun p => (g p)^2)).sum = (defectCount a (ps.filter bs.contains) : ℚ) := by
    have eq : (ps.map (fun p => (g p)^2)) = ps.map (fun p => if bs.contains p then (f p)^2 else 0) := by
      apply List.map_congr_left
      intro p _
      by_cases h : p ∈ bs <;> simp [g,h]
    rw [eq,mask_sum]
    exact squares a _
  have sf := pair_square f ps
  have sg := pair_square g ps
  have squareF : (ps.map (fun p => (f p)^2)).sum = (defectCount a ps : ℚ) := squares a ps
  rw [sumReal,squareF] at sf
  rw [sumG,squareG] at sg
  rw [crossRows,across]
  linear_combination (2*(k : ℚ))*sf - (4*(k : ℚ))*sg

private theorem lock_cost (a : Nat → Bool) (k : Int) (ps : List Key) :
    energyCost a (ps.map (uniformRow (-9*k))) = (9*(k : ℚ))*(2*(defectCount a ps : ℚ) - ps.length) := by
  induction ps with
  | nil => norm_num [energyCost,defectCount]
  | cons p ps ih =>
    simp only [energyCost,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases h : a p.1 <;> cases j : a p.2 <;>
      simp [uniformRow,couplingCost,edge_value,spin,defectCount,h,j] <;> ring

theorem scaffold_floor (a : Nat → Bool) (k : Int) (ps bs : List Key) (hk : 0 ≤ k)
    (width : (ps.filter bs.contains).length ≤ 8) :
    -(9*(k : ℚ))*ps.length ≤ energyCost a (scaffold k ps bs) := by
  let b := ps.filter bs.contains
  let c := ps.filter (fun p => !bs.contains p)
  have bwidth : (defectCount a b : Int) ≤ 8 := by
    exact_mod_cast (show defectCount a b ≤ 8 from (List.countP_le_length ..).trans width)
  have low := scalar_bound (defectCount a b) (defectCount a c) (spinSum a b) (spinSum a c)
    (abs_sum a b) (abs_sum a c) bwidth
  have lowQ : (0 : ℚ) ≤ ((spinSum a b : ℚ) + spinSum a c)^2 - 2*(spinSum a b : ℚ)^2 +
      10*(defectCount a b : ℚ) + 8*(defectCount a c : ℚ) := by exact_mod_cast low
  have ss : (spinSum a ps : ℚ) = (spinSum a b : ℚ) + spinSum a c := by exact_mod_cast sum_split a bs.contains ps
  have dd : (defectCount a ps : ℚ) = (defectCount a b : ℚ) + defectCount a c := by
    exact_mod_cast defects_split a bs.contains ps
  have hkQ : (0 : ℚ) ≤ k := by exact_mod_cast hk
  have combined := mul_nonneg (show (0 : ℚ) ≤ 2*k by positivity) lowQ
  simp only [scaffold,append_cost,lock_cost,cross_cost,ss,dd]
  linarith only [combined]

theorem scaffold_equal (a : Nat → Bool) (k : Int) (ps bs : List Key)
    (same : ∀ p ∈ ps, a p.1 = a p.2) : energyCost a (scaffold k ps bs) = -(9*(k : ℚ))*ps.length := by
  have zero (xs : List Key) (sub : xs ⊆ ps) : spinSum a xs = 0 ∧ defectCount a xs = 0 := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons p ls ih =>
      have hit := same p (sub List.mem_cons_self)
      obtain ⟨s,d⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [spinSum,defectCount,List.map_cons,List.sum_cons,List.countP_cons] at s d ⊢
      rw [s,d]
      simp [difference,hit]
  obtain ⟨s,d⟩ := zero ps (fun _ h => h)
  obtain ⟨t,n⟩ := zero (ps.filter bs.contains) List.filter_sublist.subset
  rw [scaffold,append_cost,lock_cost,cross_cost,s,d,t,n]
  push_cast
  ring

def keeper (rows : List Coupling) (p : Key) : Nat :=
  if (liveNames rows).contains p.2 then p.2 else p.1

private def keepTable (ps : List Key) (rows : List Coupling) : Table :=
  ps.flatMap (fun p => [(p.1,(keeper rows p,false)),(p.2,(keeper rows p,false))])

private theorem keep_lookup {ps : List Key} {rows : List Coupling} (distinct : (endpoints ps).Nodup)
    {p : Key} (used : p ∈ ps) {v : Nat} (side : v = p.1 ∨ v = p.2) :
    lookup (keepTable ps rows) v = (keeper rows p,false) := by
  have nd : ((keepTable ps rows).map Prod.fst).Nodup := by
    simpa only [keepTable,List.map_flatMap,List.map_cons,List.map_nil,endpoints] using distinct
  have seen : (v,(keeper rows p,false)) ∈ keepTable ps rows := by
    apply List.mem_flatMap.mpr
    exact ⟨p,used,by rcases side with rfl | rfl <;> simp⟩
  have found := Recover.find_key (key := Prod.fst) nd seen
  simp [lookup,found]

private theorem lift_payload {ps : List Key} {rows : List Coupling} (distinct : (endpoints ps).Nodup)
    (carried : ∀ r ∈ rows, r.1.1 ∈ ps.map (keeper rows) ∧ r.1.2 ∈ ps.map (keeper rows))
    (a : Nat → Bool) : energyCost (expand (keepTable ps rows) a) rows = energyCost a rows := by
  have keeps {v : Nat} (used : v ∈ ps.map (keeper rows)) : expand (keepTable ps rows) a v = a v := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    have side : keeper rows p = p.1 ∨ keeper rows p = p.2 := by unfold keeper; split <;> simp
    simp [expand,keep_lookup distinct hp side]
  unfold energyCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have ⟨u,v⟩ := carried r hr
  simp only [couplingCost,product,keeps u,keeps v]

theorem scaffold_delete_exact (k t : Int) (ps bs : List Key) (rows : List Coupling) (hk : 0 ≤ k)
    (width : (ps.filter bs.contains).length ≤ 8) (distinct : (endpoints ps).Nodup)
    (carried : ∀ r ∈ rows, r.1.1 ∈ ps.map (keeper rows) ∧ r.1.2 ∈ ps.map (keeper rows)) :
    Feasible (t,scaffold k ps bs ++ rows) ↔ Feasible (t+9*k*(ps.length : Int),rows) := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨a,?_⟩
    change energyCost a (scaffold k ps bs ++ rows) ≤ (t : ℚ) at fit
    rw [append_cost] at fit
    have floor := scaffold_floor a k ps bs hk width
    change energyCost a rows ≤ ((t+9*k*(ps.length : Int) : Int) : ℚ)
    push_cast
    linarith only [fit,floor]
  · rintro ⟨a,fit⟩
    let b := expand (keepTable ps rows) a
    refine ⟨b,?_⟩
    have locked (p : Key) (used : p ∈ ps) : b p.1 = b p.2 := by
      simp [b,expand,keep_lookup distinct used (v := p.1) (.inl rfl),
        keep_lookup distinct used (v := p.2) (.inr rfl)]
    change energyCost b (scaffold k ps bs ++ rows) ≤ (t : ℚ)
    rw [append_cost,scaffold_equal _ _ _ _ locked,lift_payload distinct carried]
    change energyCost a rows ≤ ((t+9*k*(ps.length : Int) : Int) : ℚ) at fit
    push_cast at fit
    linarith only [fit]

#print axioms scaffold_floor
#print axioms scaffold_delete_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
