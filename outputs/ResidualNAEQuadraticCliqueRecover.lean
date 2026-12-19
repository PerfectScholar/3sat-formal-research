import ResidualNAEQuadraticCliqueNarrowTable
import ResidualNAEQuadraticCliqueEntry
import Mathlib.Data.Nat.Sqrt

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover

set_option maxHeartbeats 3200000

def weightAt (es : List Coupling) (key : Key) : Nat :=
  ((es.find? (fun r => r.1 == key)).getD ((0,0),0)).2.natAbs

def anchorNames (names : List Nat) : Nat × Nat × Nat :=
  (names.headD 0, (names.drop 1).headD 0, (names.drop 2).headD 0)

def anchorWeight (es : List Coupling) (v : Nat × Nat × Nat) : Nat :=
  Nat.sqrt (weightAt es (edge v.1 v.2.1) * weightAt es (edge v.1 v.2.2) /
    (2 * weightAt es (edge v.2.1 v.2.2)))

def fromAnchor (es : List Coupling) (anchor root x : Nat) : Nat :=
  if x == anchor then root else weightAt es (edge anchor x) / (2*root)

def label (names : List Nat) (w : Nat → Nat) : List VertexWeight := names.map (fun x => (x,w x))

def guess (es : List Coupling) (names : List Nat) : List VertexWeight :=
  let v := anchorNames names
  label names (fromAnchor es v.1 (anchorWeight es v))

def validate (es : List Coupling) (ws : List VertexWeight) : Bool :=
  let template := weightedRows ws
  decide (3 ≤ ws.length) && ws.all (fun r => decide (0 < r.2)) &&
    (es.length == template.length) && es.all template.contains

def recoverOn (es : List Coupling) (names : List Nat) : Option (List VertexWeight) :=
  let ws := guess es names
  if validate es ws then some ws else none

def Factorization (es : List Coupling) (names : List Nat) (ws : List VertexWeight) : Prop :=
  ws.map Prod.fst = names ∧ 3 ≤ ws.length ∧ (∀ p ∈ ws, 0 < p.2) ∧ es.Perm (weightedRows ws)

theorem find_key {α β : Type} [BEq β] [LawfulBEq β] {rs : List α} {key : α → β}
    (unique : (rs.map key).Nodup) {r : α} (seen : r ∈ rs) :
    rs.find? (fun row => key row == key r) = some r := by
  cases h : rs.find? (fun row => key row == key r) with
  | none =>
    have miss := List.find?_eq_none.mp h r seen
    simp at miss
  | some hit =>
    have equal := beq_iff_eq.mp (List.find?_some (p := fun row => key row == key r) h)
    exact congrArg some (List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some h) seen equal)

private theorem edge_symm (a b : Nat) : edge a b = edge b a := by
  rcases lt_trichotomy a b with lt | eq | gt
  · simp [edge,lt.le,not_le_of_gt lt]
  · subst b
    rfl
  · simp [edge,gt.le,not_le_of_gt gt]

private theorem pair_present {names : List Nat} {u v : Nat} (hu : u ∈ names) (hv : v ∈ names)
    (different : u ≠ v) : (u,v) ∈ pairs names ∨ (v,u) ∈ pairs names := by
  induction names with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | tailU
    · have seen := (List.mem_cons.mp hv).resolve_left different.symm
      exact Or.inl (by rw [pairs_cons]; exact List.mem_append_left _ (List.mem_map_of_mem seen))
    · rcases List.mem_cons.mp hv with rfl | tailV
      · exact Or.inr (by rw [pairs_cons]; exact List.mem_append_left _ (List.mem_map_of_mem tailU))
      · rcases ih tailU tailV with h | h
        · exact Or.inl (by rw [pairs_cons]; exact List.mem_append_right _ h)
        · exact Or.inr (by rw [pairs_cons]; exact List.mem_append_right _ h)

theorem pairs_map {α β : Type} (f : α → β) (xs : List α) :
    pairs (xs.map f) = (pairs xs).map (fun p => (f p.1,f p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,List.map_map,Function.comp_def]

theorem product_present {es : List Coupling} {names : List Nat} {w : Nat → Nat}
    (cover : es.Perm (weightedRows (label names w))) {u v : Nat}
    (hu : u ∈ names) (hv : v ∈ names) (different : u ≠ v) :
    (edge u v, (2 : Int)*(w u : Int)*(w v : Int)) ∈ es := by
  apply cover.mem_iff.mpr
  rw [weightedRows,label,pairs_map,List.map_map]
  rcases pair_present hu hv different with forward | backward
  · exact List.mem_map.mpr ⟨(u,v),forward,rfl⟩
  · refine List.mem_map.mpr ⟨(v,u),backward,?_⟩
    change (edge v u, (2 : Int)*(w v : Int)*(w u : Int)) = _
    rw [edge_symm v u]
    congr 1
    ring

private theorem product_read {es : List Coupling} {names : List Nat} {w : Nat → Nat}
    (norm : Fixed.Canonical es) (cover : es.Perm (weightedRows (label names w))) {u v : Nat}
    (hu : u ∈ names) (hv : v ∈ names) (different : u ≠ v) :
    weightAt es (edge u v) = 2*w u*w v := by
  have h := find_key norm.1 (product_present cover hu hv different)
  simp [weightAt,h,Int.natAbs_mul]

theorem guess_recovers {es : List Coupling} {names : List Nat} {w : Nat → Nat}
    (norm : Fixed.Canonical es) (unique : names.Nodup) (enough : 3 ≤ names.length)
    (positive : ∀ x ∈ names, 0 < w x) (cover : es.Perm (weightedRows (label names w))) :
    guess es names = label names w := by
  obtain _ | ⟨u,_ | ⟨v,_ | ⟨z,tail⟩⟩⟩ := names <;> simp at enough
  let names := u::v::z::tail
  have hu : u ∈ names := by simp [names]
  have hv : v ∈ names := by simp [names]
  have hz : z ∈ names := by simp [names]
  have apart := List.nodup_cons.mp unique
  have other := List.nodup_cons.mp apart.2
  have uv : u ≠ v := fun eq => apart.1 (by simp [eq])
  have uz : u ≠ z := fun eq => apart.1 (by simp [eq])
  have vz : v ≠ z := fun eq => other.1 (by simp [eq])
  have rootPositive : 0 < 2*w u := Nat.mul_pos (by decide) (positive u hu)
  have denominator : 0 < 2*(2*w v*w z) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) (positive v hv)) (positive z hz))
  have root : anchorWeight es (u,v,z) = w u := by
    rw [anchorWeight,product_read norm cover hu hv uv,product_read norm cover hu hz uz,
      product_read norm cover hv hz vz]
    have factor : (2*w u*w v)*(2*w u*w z) = (2*(2*w v*w z))*(w u*w u) := by ring
    rw [factor,Nat.mul_div_cancel_left _ denominator,Nat.sqrt_eq]
  change label names (fromAnchor es u (anchorWeight es (u,v,z))) = label names w
  rw [root,label,label,List.map_inj_left]
  intro x present
  by_cases same : x = u
  · subst x
    simp [fromAnchor]
  · have no : (x == u) = false := Bool.eq_false_of_not_eq_true (fun h => same (beq_iff_eq.mp h))
    simp only [fromAnchor,no,Bool.false_eq_true,ite_false]
    rw [product_read norm cover hu present (Ne.symm same),Nat.mul_div_cancel_left _ rootPositive]

theorem recover_exact {es : List Coupling} {names : List Nat} {ws : List VertexWeight}
    (norm : Fixed.Canonical es) (h : recoverOn es names = some ws) : Factorization es names ws := by
  cases ok : validate es (guess es names) with
  | false => simp [recoverOn,ok] at h
  | true =>
    have shape : guess es names = ws := Option.some.inj (by simpa [recoverOn,ok] using h)
    have checks : ((decide (3 ≤ ws.length) && ws.all (fun r => decide (0 < r.2))) &&
        (es.length == (weightedRows ws).length)) && es.all (weightedRows ws).contains = true := by
      rw [← shape]
      exact ok
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨start,card⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨enough,positive⟩ := Bool.and_eq_true_iff.mp start
    refine ⟨?_,of_decide_eq_true enough,fun r hr => of_decide_eq_true (List.all_eq_true.mp positive r hr),?_⟩
    · rw [← shape]
      simp [guess,label,List.map_map,Function.comp_def]
    · have distinct : es.Nodup := List.Nodup.of_map Prod.fst norm.1
      have within : es ⊆ weightedRows ws := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp last r hr)
      exact (distinct.subperm within).perm_of_length_le (beq_iff_eq.mp card).symm.le

theorem recover_complete {es : List Coupling} {names : List Nat} {ws : List VertexWeight}
    (norm : Fixed.Canonical es) (unique : names.Nodup) (h : Factorization es names ws) :
    recoverOn es names = some ws := by
  obtain ⟨keys,enough,positive,cover⟩ := h
  let w := fun x => ((ws.find? (fun r => r.1 == x)).getD (0,0)).2
  have nodup : (ws.map Prod.fst).Nodup := keys ▸ unique
  have weight (p : VertexWeight) (seen : p ∈ ws) : w p.1 = p.2 := by
    simp [w,find_key nodup seen]
  have rows : label names w = ws := by
    rw [← keys,label,List.map_map]
    calc
      _ = ws.map id := by
        apply List.map_congr_left
        intro p seen
        exact Prod.ext rfl (weight p seen)
      _ = _ := List.map_id _
  have pos : ∀ x ∈ names, 0 < w x := by
    intro x hx
    have seen : (x,w x) ∈ label names w := List.mem_map_of_mem hx
    rw [rows] at seen
    exact positive (x,w x) seen
  have size : 3 ≤ names.length := by simpa [← keys] using enough
  have found := guess_recovers norm unique size pos (rows.symm ▸ cover)
  have accepted : validate es ws = true := by
    simp only [validate,Bool.and_eq_true_iff]
    exact ⟨⟨⟨decide_eq_true enough,List.all_eq_true.mpr (fun r hr => decide_eq_true (positive r hr))⟩,
      beq_iff_eq.mpr cover.length_eq⟩,List.all_eq_true.mpr (fun r hr => List.contains_iff_mem.mpr (cover.mem_iff.mp hr))⟩
  simp [recoverOn,found,rows,accepted]

theorem factorization_unique {es : List Coupling} {names : List Nat} {x y : List VertexWeight}
    (norm : Fixed.Canonical es) (unique : names.Nodup)
    (hx : Factorization es names x) (hy : Factorization es names y) : x = y :=
  Option.some.inj ((recover_complete norm unique hx).symm.trans (recover_complete norm unique hy))

#print axioms guess_recovers
#print axioms recover_exact
#print axioms recover_complete
#print axioms factorization_unique

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
