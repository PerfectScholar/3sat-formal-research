import ResidualNAEQuadraticAlternating

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Alternating

open Budget (mass edgeMass termMass)
open Iteration (advance tick)
open scoped BigOperators

set_option maxHeartbeats 2000000

private def charge (v : Nat) (r : Coupling) : Nat :=
  if touches v r then r.2.natAbs else 0

private def spokeMass (v : Nat) (es : List Coupling) : Nat :=
  (es.map (charge v)).sum

private theorem sum_nonneg_entries (xs : List Nat) {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right ..
    · exact (ih tail).trans (Nat.le_add_left ..)

private theorem local_weight (v : Nat) (es : List Coupling) {s : Term}
    (used : s ∈ negateTerms (localTerms (spokes v es))) : s.2.natAbs ≤ 32*spokeMass v es := by
  let trimmed := es.filter (touches v)
  have same : spokes v trimmed = spokes v es := by
    simp [trimmed,spokes,List.filter_filter]
  have appears : s ∈ polynomial ([v],trimmed) := by
    apply List.mem_append.mpr
    right
    exact List.mem_flatMap.mpr ⟨v,List.mem_singleton_self _,by rwa [same]⟩
  apply Iteration.polynomial_bound (es := trimmed) (cs := [v]) ?_ appears
  intro r hr
  obtain ⟨inEs,near⟩ := List.mem_filter.mp hr
  have eq : charge v r = r.2.natAbs := by simp [charge,near]
  rw [← eq]
  exact sum_nonneg_entries _ (List.mem_map_of_mem inEs)

private theorem sum_cap {α : Type} (xs : List α) (w : α → Nat) (m : Nat)
    (h : ∀ x ∈ xs, w x ≤ m) : (xs.map w).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have head := h _ List.mem_cons_self
    have tail := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    omega

private theorem local_mass (v : Nat) (es : List Coupling) :
    termMass (negateTerms (localTerms (spokes v es))) ≤ 256*spokeMass v es := by
  have size : (negateTerms (localTerms (spokes v es))).length ≤ 8 := by
    simp only [negateTerms,localTerms,emit,List.length_map]
    split
    · decide
    · exact (List.length_filter_le ..).trans (by decide)
  calc
    termMass _ ≤ (negateTerms (localTerms (spokes v es))).length*(32*spokeMass v es) :=
      sum_cap _ _ _ (fun _ used => local_weight v es used)
    _ ≤ 8*(32*spokeMass v es) := Nat.mul_le_mul_right _ size
    _ = 256*spokeMass v es := by omega

private theorem charge_total (cs : Centres) {r : Coupling}
    (h : r.1.1 ≠ r.1.2 → r.1.1 ∈ cs → r.1.2 ∉ cs) :
    (∑ v ∈ cs.toFinset, charge v r) = if hasCentre cs r then r.2.natAbs else 0 := by
  obtain ⟨⟨x,y⟩,w⟩ := r
  by_cases same : x = y
  · subst y
    simp [charge,touches,hasCentre]
  have apart (v : Nat) (away : v ≠ x ∧ v ≠ y) : charge v ((x,y),w) = 0 := by
    simp [charge,touches,Ne.symm away.1,Ne.symm away.2]
  by_cases hx : x ∈ cs
  · have hy : y ∉ cs := h same hx
    rw [Finset.sum_eq_single x]
    · simp [charge,touches,hasCentre,same,hx]
    · intro v hv nv
      exact apart v ⟨nv,fun eq => hy (eq ▸ List.mem_toFinset.mp hv)⟩
    · intro no
      exact (no (List.mem_toFinset.mpr hx)).elim
  · by_cases hy : y ∈ cs
    · rw [Finset.sum_eq_single y]
      · simp [charge,touches,hasCentre,same,hy]
      · intro v hv nv
        exact apart v ⟨fun eq => hx (eq ▸ List.mem_toFinset.mp hv),nv⟩
      · intro no
        exact (no (List.mem_toFinset.mpr hy)).elim
    · have z : (∑ v ∈ cs.toFinset, charge v ((x,y),w)) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have used := List.mem_toFinset.mp hv
        exact apart v ⟨fun eq => hx (eq ▸ used),fun eq => hy (eq ▸ used)⟩
      simp [z,hasCentre,hx,hy]

private theorem edge_partition (cs : Centres) (es : List Coupling) (ind : independent cs es = true) :
    edgeMass (exterior cs es) + (∑ v ∈ cs.toFinset, spokeMass v es) = edgeMass es := by
  induction es with
  | nil => simp [edgeMass,exterior,spokeMass]
  | cons r es ih =>
    have hr : r.1.1 ≠ r.1.2 → r.1.1 ∈ cs → r.1.2 ∉ cs := by
      intro off hx hy
      have ok := List.all_eq_true.mp ind r List.mem_cons_self
      simp [off,hx,hy] at ok
    have tail := ih (List.all_eq_true.mpr
      (fun t ht => List.all_eq_true.mp ind t (List.mem_cons_of_mem _ ht)))
    have split : (∑ v ∈ cs.toFinset, spokeMass v (r::es)) =
        (∑ v ∈ cs.toFinset, charge v r) + (∑ v ∈ cs.toFinset, spokeMass v es) := by
      simp only [spokeMass,List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [split,charge_total cs hr]
    cases near : hasCentre cs r
    · have keep : exterior cs (r::es) = r :: exterior cs es := by simp [exterior,near]
      rw [keep]
      change r.2.natAbs + edgeMass (exterior cs es) +
        (0 + ∑ v ∈ cs.toFinset, spokeMass v es) = r.2.natAbs + edgeMass es
      omega
    · have drop : exterior cs (r::es) = exterior cs es := by simp [exterior,near]
      rw [drop]
      change edgeMass (exterior cs es) +
        (r.2.natAbs + ∑ v ∈ cs.toFinset, spokeMass v es) = r.2.natAbs + edgeMass es
      omega

private theorem mass_append (a b : Terms) : termMass (a ++ b) = termMass a + termMass b := by
  simp [termMass]

private theorem all_local_mass (cs : Centres) (es : List Coupling) (distinct : cs.Nodup) :
    termMass (cs.flatMap fun v => negateTerms (localTerms (spokes v es))) ≤
      256*(∑ v ∈ cs.toFinset, spokeMass v es) := by
  induction cs with
  | nil => simp [termMass]
  | cons v cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,mass_append,List.toFinset_cons,Finset.sum_insert (by simpa using fresh),
      Nat.mul_add]
    exact Nat.add_le_add (local_mass v es) (ih tail)

private theorem base_mass (es : List Coupling) : termMass (baseTerms es) = 8 * edgeMass es := by
  induction es with
  | nil => simp [termMass,edgeMass,baseTerms]
  | cons r es ih =>
    have head : (8*r.2).natAbs = 8*r.2.natAbs := by rw [Int.natAbs_mul]; rfl
    change (8*r.2).natAbs + termMass (baseTerms es) = 8*(r.2.natAbs + edgeMass es)
    rw [head,ih,Nat.mul_add]

theorem polynomial_mass (cs : Centres) (es : List Coupling) (distinct : cs.Nodup)
    (ind : independent cs es = true) : termMass (polynomial (cs,es)) ≤ 256*edgeMass es := by
  change termMass (baseTerms (exterior cs es) ++
    cs.flatMap (fun v => negateTerms (localTerms (spokes v es)))) ≤ _
  rw [mass_append,base_mass]
  have parts := edge_partition cs es ind
  have localMass := all_local_mass cs es distinct
  omega

theorem advance_mass {e r : Energy} {cs : Centres} (h : advance e = some (cs,r)) :
    mass r ≤ 256*mass e := by
  obtain ⟨_,ts,ok,rfl⟩ := Iteration.advance_data h
  obtain ⟨ready,_,eq⟩ := Iteration.reduced_data ok
  obtain ⟨unique,ind⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1
  have weight : (8*e.1).natAbs = 8*e.1.natAbs := by rw [Int.natAbs_mul]; rfl
  have moved := (Budget.install_mass_bound ts).trans ((eq ▸ Budget.aggregate_mass (polynomial (cs,e.2))).trans
    (polynomial_mass cs e.2 (of_decide_eq_true unique) ind))
  have shift := Int.natAbs_sub_le (8*e.1) (weightAt ts [])
  rw [weight] at shift
  change (8*e.1 - weightAt ts []).natAbs + edgeMass (Iteration.pairs ts) ≤ 256*mass e
  unfold mass
  omega

theorem tick_mass (e : Energy) : mass (tick e) ≤ 256*mass e := by
  cases h : advance e with
  | none => simpa [tick,h] using (show mass e ≤ 256*mass e by omega)
  | some r =>
    obtain ⟨cs,next⟩ := r
    simpa [tick,h] using advance_mass h

#print axioms polynomial_mass
#print axioms advance_mass
#print axioms tick_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.Alternating
