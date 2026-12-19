import ResidualNAEQuadraticBudgetClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking

open Budget (defect preferred)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)

set_option maxHeartbeats 1800000

abbrev Triangle := Coupling × Coupling × Coupling

def edges (t : Triangle) : List Coupling := [t.1,t.2.1,t.2.2]

def valid (t : Triangle) : Bool :=
  let xy := t.1.1
  let xz := t.2.1.1
  let yz := t.2.2.1
  decide (xy.1 < xy.2) && decide (xy.2 < xz.2) &&
    (xy.1 == xz.1) && (xy.2 == yz.1) && (xz.2 == yz.2) &&
    ((preferred t.1 ^^ preferred t.2.1) != preferred t.2.2)

def candidates (es : List Coupling) : List Triangle :=
  es.flatMap (fun p => es.flatMap (fun q =>
    (es.filter (fun r => valid (p,q,r))).map (fun r => (p,q,r))))

def lead (ts : List Triangle) (r : Coupling) : Option Triangle :=
  ts.find? (fun t => (edges t).contains r)

def elected (ts : List Triangle) (t : Triangle) : Bool :=
  (edges t).all (fun r => lead ts r == some t)

def selected (es : List Coupling) : List Triangle :=
  let ts := (candidates es).eraseDups
  ts.filter (elected ts)

def covered (ts : List Triangle) : List Coupling := ts.flatMap edges

def penalty (r : Coupling) : Nat := 2*r.2.natAbs

def lane (t : Triangle) : Nat := min (penalty t.1) (min (penalty t.2.1) (penalty t.2.2))

def baseline (ts : List Triangle) : Nat := (ts.map lane).sum

def credit (ts : List Triangle) (r : Coupling) : Nat :=
  ((lead ts r).map lane).getD 0

def surcharge (ts : List Triangle) (r : Coupling) : Nat := penalty r - credit ts r

theorem valid_data {t : Triangle} (h : valid t = true) :
    t.1.1.1 < t.1.1.2 ∧ t.1.1.2 < t.2.1.1.2 ∧
    t.1.1.1 = t.2.1.1.1 ∧ t.1.1.2 = t.2.2.1.1 ∧ t.2.1.1.2 = t.2.2.1.2 ∧
    (preferred t.1 ^^ preferred t.2.1) ≠ preferred t.2.2 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  tauto

private theorem valid_distinct {t : Triangle} (h : valid t = true) : (edges t).Nodup := by
  obtain ⟨xy,yz,x,y,z,_⟩ := valid_data h
  have pq : t.1 ≠ t.2.1 := by
    intro eq
    have ab := congrArg (fun k : Coupling => k.1.2) eq
    omega
  have pr : t.1 ≠ t.2.2 := by
    intro eq
    have ab := congrArg (fun k : Coupling => k.1.1) eq
    omega
  have qr : t.2.1 ≠ t.2.2 := by
    intro eq
    have ab := congrArg (fun k : Coupling => k.1.1) eq
    omega
  simp [edges,pq,pr,qr]

theorem candidate_data {es : List Coupling} {t : Triangle} (h : t ∈ candidates es) :
    valid t = true ∧ edges t ⊆ es := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,last⟩ := List.mem_flatMap.mp tail
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp last
  obtain ⟨inside,yes⟩ := List.mem_filter.mp hr
  refine ⟨yes,?_⟩
  intro s hs
  rcases (show s = p ∨ s = q ∨ s = r by simpa [edges] using hs) with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact inside

private theorem selected_candidate {es : List Coupling} {t : Triangle} (h : t ∈ selected es) :
    t ∈ candidates es :=
  List.mem_eraseDups.mp (List.mem_filter.mp h).1

theorem selected_valid {es : List Coupling} {t : Triangle} (h : t ∈ selected es) : valid t = true :=
  (candidate_data (selected_candidate h)).1

theorem covered_inside (es : List Coupling) : covered (selected es) ⊆ es := by
  intro r hr
  obtain ⟨t,ht,side⟩ := List.mem_flatMap.mp hr
  exact (candidate_data (selected_candidate ht)).2 side

theorem covered_nodup (es : List Coupling) : (covered (selected es)).Nodup := by
  let ts := (candidates es).eraseDups
  have nodup : (selected es).Nodup := (List.nodup_eraseDups _).filter _
  apply List.nodup_flatMap.mpr
  refine ⟨fun t ht => valid_distinct (selected_valid ht),?_⟩
  apply List.Pairwise.imp_of_mem _ nodup
  intro a b ha hb ne
  apply List.disjoint_left.mpr
  intro r usedA usedB
  have electA : elected ts a = true := (List.mem_filter.mp ha).2
  have electB : elected ts b = true := (List.mem_filter.mp hb).2
  have hitA := beq_iff_eq.mp (List.all_eq_true.mp electA r usedA)
  have hitB := beq_iff_eq.mp (List.all_eq_true.mp electB r usedB)
  exact ne (Option.some.inj (hitA.symm.trans hitB))

private theorem parity_law (a : Nat → Bool) (x y z : Nat) :
    (edgeBit a (x,y) ^^ edgeBit a (x,z)) = edgeBit a (y,z) := by
  unfold edgeBit
  cases a x <;> cases a y <;> cases a z <;> rfl

private theorem count_defect (a : Nat → Bool) (r : Coupling) (ne : r.1.1 ≠ r.1.2)
    (bad : edgeBit a r.1 ≠ preferred r) : defect a r = penalty r := by
  simp [defect,penalty,ne,bad]

theorem triangle_bound (a : Nat → Bool) {t : Triangle} (h : valid t = true) :
    lane t ≤ ((edges t).map (defect a)).sum := by
  obtain ⟨xy,yz,x,y,z,conflict⟩ := valid_data h
  have parity : (edgeBit a t.1.1 ^^ edgeBit a t.2.1.1) = edgeBit a t.2.2.1 := by
    rw [show t.2.1.1 = (t.1.1.1,t.2.1.1.2) from Prod.ext x.symm rfl,
      show t.2.2.1 = (t.1.1.2,t.2.1.1.2) from Prod.ext y.symm z.symm]
    exact parity_law _ _ _ _
  have missed : edgeBit a t.1.1 ≠ preferred t.1 ∨
      edgeBit a t.2.1.1 ≠ preferred t.2.1 ∨ edgeBit a t.2.2.1 ≠ preferred t.2.2 := by
    by_contra! fit
    rw [fit.1,fit.2.1,fit.2.2] at parity
    exact conflict parity
  change lane t ≤ defect a t.1 + (defect a t.2.1 + (defect a t.2.2 + 0))
  rcases missed with l | m | r
  · have floor := Nat.min_le_left (penalty t.1) (min (penalty t.2.1) (penalty t.2.2))
    rw [count_defect a _ xy.ne l]
    exact floor.trans (Nat.le_add_right ..)
  · have floor : lane t ≤ penalty t.2.1 := (Nat.min_le_right ..).trans (Nat.min_le_left ..)
    rw [count_defect a _ (by omega) m]
    omega
  · have floor : lane t ≤ penalty t.2.2 := (Nat.min_le_right ..).trans (Nat.min_le_right ..)
    rw [count_defect a _ (by omega) r]
    omega

private theorem packed_bound (a : Nat → Bool) (ts : List Triangle)
    (h : ∀ t ∈ ts, valid t = true) : baseline ts ≤ ((covered ts).map (defect a)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change lane t + baseline ts ≤ ((edges t ++ covered ts).map (defect a)).sum
    rw [List.map_append,List.sum_append]
    exact Nat.add_le_add (triangle_bound a (h _ List.mem_cons_self))
      (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private theorem sum_le_of_subset {α : Type} {xs ys : List α} (unique : xs.Nodup) (sub : xs ⊆ ys)
    (w : α → Nat) : (xs.map w).sum ≤ (ys.map w).sum := by
  obtain ⟨zs,eq,part⟩ := List.subperm_iff.mp (unique.subperm sub)
  exact ((part.map w).sum_le_sum (fun _ _ => Nat.zero_le _)).trans ((eq.map w).sum_eq.le)

theorem baseline_bound (a : Nat → Bool) (es : List Coupling) :
    baseline (selected es) ≤ (es.map (defect a)).sum :=
  (packed_bound a _ (fun _ h => selected_valid h)).trans
    (sum_le_of_subset (covered_nodup es) (covered_inside es) _)

private theorem penalty_ge_lane {t : Triangle} {r : Coupling} (h : r ∈ edges t) :
    lane t ≤ penalty r := by
  rcases (show r = t.1 ∨ r = t.2.1 ∨ r = t.2.2 by simpa [edges] using h) with rfl | rfl | rfl
  · exact Nat.min_le_left ..
  · exact (Nat.min_le_right ..).trans (Nat.min_le_left ..)
  · exact (Nat.min_le_right ..).trans (Nat.min_le_right ..)

private theorem sum_at_least {α : Type} {xs : List α} {x : α} (h : x ∈ xs) (w : α → Nat) :
    w x ≤ (xs.map w).sum :=
  sum_le_of_subset (xs := [x]) (by simp) (by simpa using h) w

private theorem surcharge_inside (a : Nat → Bool) (ts : List Triangle) {r : Coupling}
    (validity : ∀ t ∈ ts, valid t = true) (used : r ∈ covered ts)
    (bad : defect a r = penalty r) :
    baseline ts + surcharge ts r ≤ ((covered ts).map (defect a)).sum := by
  induction ts with
  | nil => cases used
  | cons t ts ih =>
    have tail : ∀ u ∈ ts, valid u = true := fun u hu => validity u (List.mem_cons_of_mem _ hu)
    change r ∈ edges t ++ covered ts at used
    change lane t + baseline ts + surcharge (t::ts) r ≤ ((edges t ++ covered ts).map (defect a)).sum
    rw [List.map_append,List.sum_append]
    by_cases hit : r ∈ edges t
    · have discount : surcharge (t::ts) r = penalty r - lane t := by
        simp only [surcharge,credit,lead,List.find?_cons,List.contains_iff_mem.mpr hit,
          Option.map_some,Option.getD_some]
      rw [discount]
      have canPay := penalty_ge_lane hit
      have first := sum_at_least hit (defect a)
      have later := packed_bound a ts tail
      omega
    · have discount : surcharge (t::ts) r = surcharge ts r := by
        have miss : (edges t).contains r = false := Bool.eq_false_of_not_eq_true
          (fun yes => hit (List.contains_iff_mem.mp yes))
        simp only [surcharge,credit,lead,List.find?_cons,miss]
      rw [discount]
      have first := triangle_bound a (validity _ List.mem_cons_self)
      have later := ih tail ((List.mem_append.mp used).resolve_left hit)
      omega

theorem surcharge_bound (a : Nat → Bool) {es : List Coupling} {r : Coupling} (hr : r ∈ es)
    (bad : defect a r = penalty r) :
    baseline (selected es) + surcharge (selected es) r ≤ (es.map (defect a)).sum := by
  by_cases hit : r ∈ covered (selected es)
  · exact (surcharge_inside a _ (fun _ h => selected_valid h) hit bad).trans
      (sum_le_of_subset (covered_nodup es) (covered_inside es) _)
  · have listed : (r :: covered (selected es)).Nodup := List.nodup_cons.mpr ⟨hit,covered_nodup es⟩
    have sub : r :: covered (selected es) ⊆ es := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | tail
      · exact hr
      · exact covered_inside es tail
    have actual := sum_le_of_subset listed sub (defect a)
    have bound := packed_bound a (selected es) (fun _ h => selected_valid h)
    have extra : surcharge (selected es) r ≤ penalty r := Nat.sub_le ..
    change defect a r + ((covered (selected es)).map (defect a)).sum ≤ _ at actual
    omega

#print axioms covered_nodup
#print axioms triangle_bound
#print axioms baseline_bound
#print axioms surcharge_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking
