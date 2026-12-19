import ResidualNAEQuadraticIteration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Iteration

set_option maxHeartbeats 1700000

def Magnitudes (e : Energy) (m : Nat) : Prop :=
  e.1.natAbs ≤ m ∧ ∀ s ∈ e.2, s.2.natAbs ≤ m

def entries (base : Energy) : Nat := base.2.length + 8 * fuel base * (fuel base + 1)

private theorem centre_card {e : Energy} {cs : Centres} {next : Energy}
    (h : advance e = some (cs,next)) : cs.length ≤ fuel e := by
  obtain ⟨hp,ts,hb,_⟩ := advance_data h
  have unique : cs.Nodup := of_decide_eq_true
    ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (reduced_data hb).1).1).1)
  have incl : cs.toFinset ⊆ (liveNames e.2).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr ((picked_profile hp).2 _ (List.mem_toFinset.mp hv)).1
  have le := Finset.card_le_card incl
  rwa [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup (live_nodup _)] at le

private theorem local_count (ss : List Spoke) : (localTerms ss).length ≤ 8 := by
  unfold localTerms emit
  simp only [List.length_map]
  split
  · decide
  · exact List.length_filter_le ..

private theorem flatMap_count {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have hx := h _ List.mem_cons_self
    have tail := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    omega

theorem polynomial_count (p : Input) : (polynomial p).length ≤ p.2.length + 8 * p.1.length := by
  have ext : (exterior p.1 p.2).length ≤ p.2.length := List.length_filter_le ..
  have flat := flatMap_count p.1 (fun v => negateTerms (localTerms (spokes v p.2))) 8
    (fun v _ => by simpa only [negateTerms,List.length_map] using local_count (spokes v p.2))
  simp only [polynomial,baseTerms,List.length_append,List.length_map]
  omega

theorem aggregate_count (ts : Terms) : (aggregate ts).length ≤ ts.length := by
  unfold aggregate
  exact (List.length_filter_le ..).trans (by
    simp only [List.length_map]
    exact (List.eraseDups_sublist _).length_le.trans_eq (List.length_map _))

private theorem sum_abs (xs : List Int) : xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (m : Nat)
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have h₁ := h _ List.mem_cons_self
    have h₂ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    omega

private theorem term_sum_bound (ts : Terms) (k : Support) (m : Nat)
    (h : ∀ t ∈ ts, t.2.natAbs ≤ m) :
    (weightAt ts k).natAbs ≤ ts.length * m := by
  unfold weightAt
  apply (sum_abs _).trans
  rw [List.map_map]
  refine (sum_bound _ (fun t : Term => t.2.natAbs) m ?_).trans ?_
  · intro t ht
    exact h t (List.mem_filter.mp ht).1
  · exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

private theorem spin_bound (b : Bool) (w : Int) : (intSpin b w).natAbs = w.natAbs := by
  cases b <;> simp [intSpin]

private theorem weight_slot {ss : List Spoke} {i m : Nat}
    (h : ∀ t ∈ ss, t.2.natAbs ≤ m) :
    ((ss.getD i (0,0)).2).natAbs ≤ m := by
  by_cases inRange : i < ss.length
  · rw [List.getD_eq_getElem _ _ inRange]
    exact h _ (List.getElem_mem inRange)
  · have opts : ss[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inRange)
    simp [List.getD_eq_getElem?_getD,opts]

private theorem face_bound {ss : List Spoke} {m : Nat} (h : ∀ t ∈ ss, t.2.natAbs ≤ m) (p : Face) :
    (faceValue (atFour ss) p).natAbs ≤ 4*m := by
  unfold faceValue atFour
  simp only [Int.natAbs_natCast]
  let a := (ss.getD 0 (0,0)).2
  let b := intSpin p.1 (ss.getD 1 (0,0)).2
  let c := intSpin p.2.1 (ss.getD 2 (0,0)).2
  let d := intSpin p.2.2 (ss.getD 3 (0,0)).2
  change (a+b+c+d).natAbs ≤ 4*m
  have h₀ : a.natAbs ≤ m := weight_slot h
  have h₁ : b.natAbs ≤ m := by simpa only [b,spin_bound] using (weight_slot (i := 1) h)
  have h₂ : c.natAbs ≤ m := by simpa only [c,spin_bound] using (weight_slot (i := 2) h)
  have h₃ : d.natAbs ≤ m := by simpa only [d,spin_bound] using (weight_slot (i := 3) h)
  calc
    (a+b+c+d).natAbs ≤ (a+b+c).natAbs + d.natAbs := Int.natAbs_add_le ..
    _ ≤ ((a+b).natAbs + c.natAbs) + d.natAbs := Nat.add_le_add_right (Int.natAbs_add_le ..) _
    _ ≤ a.natAbs + b.natAbs + c.natAbs + d.natAbs := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le ..) _) _
    _ ≤ 4*m := by omega

private theorem local_bound {ss : List Spoke} {m : Nat} (h : ∀ t ∈ ss, t.2.natAbs ≤ m)
    {t : Term} (used : t ∈ localTerms ss) : t.2.natAbs ≤ 32*m := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  change (numerator (atFour ss) p).natAbs ≤ _
  unfold numerator
  apply (sum_abs _).trans
  rw [List.map_map]
  have le := sum_bound masks (fun phase =>
    (intSpin (signBit p phase) (faceValue (atFour ss) phase)).natAbs) (4*m)
    (fun phase _ => by rw [spin_bound]; exact face_bound h phase)
  rw [show masks.length * (4*m) = 32*m by change 8*(4*m) = _; omega] at le
  exact le

theorem polynomial_bound {es : List Coupling} {cs : Centres} {m : Nat}
    (h : ∀ e ∈ es, e.2.natAbs ≤ m) {t : Term} (used : t ∈ polynomial (cs,es)) :
    t.2.natAbs ≤ 32*m := by
  rcases List.mem_append.mp used with base | extra
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp base
    rw [Int.natAbs_mul]
    have le := h e (List.mem_filter.mp he).1
    change 8*e.2.natAbs ≤ 32*m
    omega
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp extra
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    simp only [Int.natAbs_neg]
    apply local_bound _ hs
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact h e (List.mem_filter.mp he).1

private theorem weight_result {p : Input} {ts : Terms} (h : batchReduce p = some ts)
    (s : Support) (m : Nat) (weights : ∀ e ∈ p.2, e.2.natAbs ≤ m) (L : Nat)
    (size : (polynomial p).length ≤ L) :
    (weightAt ts s).natAbs ≤ L * (L * (32*m)) := by
  obtain ⟨_,_,eq⟩ := reduced_data h
  subst ts
  have bound (t : Term) (ht : t ∈ aggregate (polynomial p)) : t.2.natAbs ≤ L*(32*m) := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact (term_sum_bound _ u _ (fun _ used => polynomial_bound weights used)).trans
      (Nat.mul_le_mul_right _ size)
  exact (term_sum_bound _ s _ bound).trans (Nat.mul_le_mul_right _ ((aggregate_count _).trans size))

theorem advance_bound {e : Energy} {cs : Centres} {next : Energy} (h : advance e = some (cs,next))
    (m L : Nat) (old : Magnitudes e m) (size : e.2.length + 8*cs.length ≤ L) :
    next.2.length ≤ e.2.length + 8 * cs.length ∧
      Magnitudes next ((8 + 32*L*L) * m) := by
  obtain ⟨_,ts,hb,rfl⟩ := advance_data h
  obtain ⟨_,_,eq⟩ := reduced_data hb
  have boundPolynomial := polynomial_count (cs,e.2)
  have len : ts.length ≤ e.2.length + 8*cs.length := by rw [← eq]; exact (aggregate_count _).trans boundPolynomial
  have boundRaw : (polynomial (cs,e.2)).length ≤ L := boundPolynomial.trans size
  refine ⟨(by simpa only [resume,pairs,List.length_map] using
    (List.length_filter_le (fun t : Term => t.1.length == 2) ts).trans len),?_,?_⟩
  · change (8 * e.1 - weightAt ts []).natAbs ≤ _
    have wc := weight_result hb [] m old.2 L boundRaw
    have ta : (8*e.1).natAbs ≤ 8*m := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ old.1
    calc
      (8 * e.1 - weightAt ts []).natAbs ≤ (8*e.1).natAbs + (weightAt ts []).natAbs := Int.natAbs_sub_le ..
      _ ≤ 8*m + L*(L*(32*m)) := Nat.add_le_add ta wc
      _ = (8 + 32*L*L)*m := by ring
  · intro r hr
    obtain ⟨t,ht,_,same⟩ := pairs_origin hr
    rw [← same]
    rw [← eq] at ht
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    have le := (term_sum_bound _ s _ (fun _ used => polynomial_bound old.2 used)).trans
      (Nat.mul_le_mul_right _ boundRaw)
    have grow : L*(32*m) ≤ (8 + 32*L*L)*m := by
      by_cases zero : L = 0
      · simp [zero]
      · have one : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr zero
        have sq : L ≤ L*L := by simpa using (Nat.mul_le_mul_left L one)
        calc
          L*(32*m) = (32*L)*m := by ring
          _ ≤ (32*(L*L))*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sq)
          _ = (32*L*L)*m := by ring
          _ ≤ (8 + 32*L*L)*m := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    exact le.trans grow

theorem iterate_live (base : Energy) (i : Nat) :
    liveNames (tick^[i] base).2 ⊆ liveNames base.2 := by
  induction i with
  | zero => exact List.Subset.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    exact ih (tick_live _ hv)

private theorem iterate_fuel (base : Energy) (i : Nat) :
    fuel (tick^[i] base) ≤ fuel base := by
  have inc : (liveNames (tick^[i] base).2).toFinset ⊆ (liveNames base.2).toFinset :=
    fun _ hv => List.mem_toFinset.mpr (iterate_live base i (List.mem_toFinset.mp hv))
  have le := Finset.card_le_card inc
  rwa [List.toFinset_card_of_nodup (live_nodup _),List.toFinset_card_of_nodup (live_nodup _)] at le

theorem reachable_bounds (base : Energy) (i m : Nat) (hi : i ≤ fuel base) (h : Magnitudes base m) :
    (tick^[i] base).2.length ≤ base.2.length + 8*fuel base*i ∧
      Magnitudes (tick^[i] base) ((8 + 32*entries base*entries base)^i * m) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    obtain ⟨oldLen,oldMag⟩ := ih (by omega)
    let e := tick^[i] base
    have nCap : fuel e ≤ fuel base := iterate_fuel _ _
    rw [Function.iterate_succ_apply']
    change (tick e).2.length ≤ _ ∧ Magnitudes (tick e) _
    cases found : advance e with
    | none =>
      simp only [tick,found,Option.map_none,Option.getD_none]
      refine ⟨oldLen.trans (by rw [Nat.mul_succ]; omega),?_⟩
      have larger : (8 + 32*entries base*entries base)^i * m ≤
          (8 + 32*entries base*entries base)^(i+1) * m := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact ⟨oldMag.1.trans larger,fun e he => (oldMag.2 e he).trans larger⟩
    | some r =>
      obtain ⟨cs,next⟩ := r
      have csFit := (centre_card found).trans nCap
      have size : e.2.length + 8*cs.length ≤ base.2.length + 8*fuel base*(i+1) := by
        change e.2.length ≤ _ at oldLen
        rw [Nat.mul_succ]
        omega
      have fit : e.2.length + 8*cs.length ≤ entries base := by
        refine size.trans ?_
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      obtain ⟨size',mag⟩ := advance_bound found _ (entries base) oldMag fit
      simp only [tick,found,Option.map_some,Option.getD_some]
      refine ⟨size'.trans size,?_⟩
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using mag

#print axioms aggregate_count
#print axioms polynomial_bound
#print axioms advance_bound
#print axioms reachable_bounds

end CanonicalResidual.NAE.QuadraticStar.Batch.Iteration
