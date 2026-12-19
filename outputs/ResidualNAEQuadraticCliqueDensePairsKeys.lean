import ResidualNAEQuadraticCliqueDensePairs

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (lookup)

set_option maxHeartbeats 4200000

def keySum (es : List Coupling) (p : Key) : Int :=
  (es.map fun r => if r.1 = p then r.2 else 0).sum

theorem key_sum_append (xs ys : List Coupling) (p : Key) :
    keySum (xs ++ ys) p = keySum xs p + keySum ys p := by
  simp [keySum]

theorem key_sum_none {es : List Coupling} {p : Key} (off : ∀ r ∈ es, r.1 ≠ p) : keySum es p = 0 := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    simp [keySum,off r List.mem_cons_self,show (rs.map (fun r => if r.1 = p then r.2 else 0)).sum = 0 from
      ih (fun q hq => off q (List.mem_cons_of_mem r hq))]

theorem key_bound (es : List Coupling) (p : Key) :
    -((Budget.edgeMass es : Nat) : Int) ≤ keySum es p ∧ keySum es p ≤ (Budget.edgeMass es : Int) := by
  induction es with
  | nil => simp [keySum,Budget.edgeMass]
  | cons r rs ih =>
    obtain ⟨lo,hi⟩ := ih
    by_cases h : r.1 = p <;> simp only [Budget.edgeMass,keySum,List.map_cons,List.sum_cons,Nat.cast_add,h,
      ↓reduceIte,zero_add] at lo hi ⊢ <;> constructor <;> omega

theorem edge_swap (u v : Nat) : edge u v = edge v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [edge,h.le,not_le_of_gt h]
  · rfl
  · simp [edge,h.le,not_le_of_gt h]

theorem edge_matches (u v x y : Nat) :
    edge u v = edge x y ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold edge
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

theorem moved_key {r : Coupling} (order : r.1.1 < r.1.2) :
    Budget.moved [] r = ([r.1.1,r.1.2],r.2) := by
  simp [Budget.moved,lookup,edgeSupport,order.ne,ordered,List.insertionSort,order.le,intSpin]

private theorem weight_eq (es : List Coupling) (p : Key)
    (order : ∀ r ∈ es, r.1.1 < r.1.2) :
    weightAt (es.map (Budget.moved [])) [p.1,p.2] = keySum es p := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    have ordered := order r List.mem_cons_self
    have key : [r.1.1,r.1.2] = [p.1,p.2] ↔ r.1 = p := by simp [Prod.ext_iff]
    have tail := ih (fun s hs => order s (List.mem_cons_of_mem r hs))
    have tailEq : (List.map Prod.snd ((rs.map (Budget.moved [])).filter (fun t => t.1 == [p.1,p.2]))).sum =
        keySum rs p := tail
    simp only [List.map_cons,moved_key ordered,weightAt,List.filter_cons]
    by_cases h : r.1 = p
    · have yes : ([r.1.1,r.1.2] == [p.1,p.2]) = true := beq_iff_eq.mpr (key.mpr h)
      simp only [yes,↓reduceIte,List.map_cons,List.sum_cons,tailEq]
      change r.2 + keySum rs p = (if r.1 = p then r.2 else 0) + keySum rs p
      simp [h]
    · have no : ([r.1.1,r.1.2] == [p.1,p.2]) = false :=
        Bool.eq_false_of_not_eq_true (fun yes => h (key.mp (beq_iff_eq.mp yes)))
      simp only [no,Bool.false_eq_true,↓reduceIte,tailEq]
      change keySum rs p = (if r.1 = p then r.2 else 0) + keySum rs p
      simp [h]

theorem normalized_key {e : Energy} (order : ∀ r ∈ e.2, r.1.1 < r.1.2) {x y : Nat} (xy : x < y) :
    TwoClasses.lookupWeight (Budget.normalize e).2 x y = keySum e.2 (x,y) := by
  let es := e.2.map (Budget.moved [])
  let k : Support := [x,y]
  have original : weightAt es k = keySum e.2 (x,y) := weight_eq e.2 (x,y) order
  rw [← original]
  have sorted : edge x y = (x,y) := by simp [edge,xy.le]
  have canon := Fixed.normalize_canonical e
  by_cases h : weightAt es k = 0
  · have none : (Budget.normalize e).2.find? (fun r => r.1 == edge x y) = none := by
      apply List.find?_eq_none.mpr
      intro r seen be
      have equal : r.1 = (x,y) := (beq_iff_eq.mp be).trans sorted
      have seen' : r ∈ Iteration.pairs (aggregate es) := seen
      obtain ⟨t,ht,keys,w⟩ := Iteration.pairs_origin seen'
      have support : t.1 = k := by rw [keys,equal]
      obtain ⟨picked,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
      exact (mem_aggregate ht).2 (by change weightAt es picked = 0; rw [show picked = k from support,h])
    simp [TwoClasses.lookupWeight,none,h]
  · have used : k ∈ es.map Prod.fst := by
      by_contra off
      have empty : es.filter (fun t => t.1 == k) = [] := List.filter_eq_nil_iff.mpr (fun t ht yes =>
        off (List.mem_map.mpr ⟨t,ht,beq_iff_eq.mp yes⟩))
      exact h (by simp [weightAt,empty])
    have term : (k,weightAt es k) ∈ aggregate es := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k,List.mem_eraseDups.mpr used,rfl⟩,bne_iff_ne.mpr h⟩
    have row : ((x,y),weightAt es k) ∈ (Budget.normalize e).2 := by
      change ((x,y),weightAt es k) ∈ (Iteration.pairs (aggregate es))
      apply List.mem_map.mpr
      exact ⟨(k,weightAt es k),List.mem_filter.mpr ⟨term,rfl⟩,rfl⟩
    have found := Recover.find_key (key := Prod.fst) canon.1 row
    simp [TwoClasses.lookupWeight,sorted,found]

#print axioms key_bound
#print axioms normalized_key

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
