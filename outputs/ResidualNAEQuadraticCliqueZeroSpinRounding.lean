import ResidualNAEQuadraticCliquePairBandImageExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

def integerSpin (b : Bool) : Int := if b then 1 else -1

def integerQuadratic (rows : List Coupling) (z : Nat → Int) : Int :=
  (rows.map (fun r => r.2*z r.1.1*z r.1.2)).sum

theorem integer_quadratic_bool (rows : List Coupling) (a : Nat → Bool) :
    integerQuadratic rows (fun v => integerSpin (a v)) = Iteration.evalInteger rows a := by
  unfold integerQuadratic Iteration.evalInteger
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  cases h : a r.1.1 <;> cases j : a r.1.2 <;> simp [integerSpin,intSpin,h,j]

private theorem fill_zero_average {rows : List Coupling}
    (off : ∀ r ∈ rows, r.1.1 ≠ r.1.2) {z : Nat → Int} {v : Nat} (zero : z v = 0) :
    integerQuadratic rows (Function.update z v 1) + integerQuadratic rows (Function.update z v (-1)) =
      2*integerQuadratic rows z := by
  have row (r : Coupling) (h : r ∈ rows) :
      r.2*(Function.update z v 1) r.1.1*(Function.update z v 1) r.1.2 +
        r.2*(Function.update z v (-1)) r.1.1*(Function.update z v (-1)) r.1.2 =
      2*(r.2*z r.1.1*z r.1.2) := by
    by_cases l : r.1.1 = v <;> by_cases m : r.1.2 = v
    · exact (off r h (l.trans m.symm)).elim
    · simp [l,m,zero]
    · simp [l,m,zero]
    · simp [l,m]; ring
  have twice (rs : List Coupling) :
      (rs.map (fun r => 2*(r.2*z r.1.1*z r.1.2))).sum = 2*integerQuadratic rs z := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [integerQuadratic,List.map_cons,List.sum_cons] at ih ⊢
      omega
  rw [← twice rows]
  unfold integerQuadratic
  rw [← List.sum_map_add]
  apply congrArg List.sum
  exact List.map_congr_left row

private theorem fill_zero_list {rows : List Coupling} (off : ∀ r ∈ rows, r.1.1 ≠ r.1.2)
    (names : List Nat) (z : Nat → Int) (ternary : ∀ v, z v = -1 ∨ z v = 0 ∨ z v = 1) :
    ∃ s : Nat → Int, integerQuadratic rows s ≤ integerQuadratic rows z ∧
      (∀ v ∈ names, s v = -1 ∨ s v = 1) ∧ (∀ v, z v ≠ 0 → s v = z v) := by
  induction names generalizing z with
  | nil => exact ⟨z,le_rfl,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    by_cases zero : z x = 0
    · have average := fill_zero_average off zero
      have existsSign : ∃ t : Int, (t = -1 ∨ t = 1) ∧
          integerQuadratic rows (Function.update z x t) ≤ integerQuadratic rows z := by
        by_cases pos : integerQuadratic rows (Function.update z x 1) ≤ integerQuadratic rows z
        · exact ⟨1,.inr rfl,pos⟩
        · exact ⟨-1,.inl rfl,by omega⟩
      obtain ⟨t,sign,lower⟩ := existsSign
      let next := Function.update z x t
      have ternary' (v : Nat) : next v = -1 ∨ next v = 0 ∨ next v = 1 := by
        by_cases same : v = x
        · subst v
          simpa [next] using sign.imp_right Or.inr
        · simpa [next,same] using ternary v
      obtain ⟨s,low,bits,keep⟩ := ih next ternary'
      have used (v : Nat) (h : z v ≠ 0) : next v = z v := by
        have off : v ≠ x := fun eq => h (eq.symm ▸ zero)
        simp [next,off]
      have chosen : s x = t := by
        have nonzero : next x ≠ 0 := by
          rcases sign with rfl | rfl <;> simp [next]
        simpa [next] using keep x nonzero
      refine ⟨s,low.trans lower,?_,fun v h => (keep v (by rwa [used v h])).trans (used v h)⟩
      intro v live
      rcases List.mem_cons.mp live with rfl | tail
      · rwa [chosen]
      · exact bits v tail
    · obtain ⟨s,low,bits,keep⟩ := ih z ternary
      refine ⟨s,low,?_,keep⟩
      intro v live
      rcases List.mem_cons.mp live with head | tail
      · subst v
        rw [keep x zero]
        rcases ternary x with l | m | r
        · exact .inl l
        · exact (zero m).elim
        · exact .inr r
      · exact bits v tail

theorem round_zero_spins (rows : List Coupling) (off : ∀ r ∈ rows, r.1.1 ≠ r.1.2)
    (z : Nat → Int) (ternary : ∀ v, z v = -1 ∨ z v = 0 ∨ z v = 1) :
    ∃ a : Nat → Bool, Iteration.evalInteger rows a ≤ integerQuadratic rows z := by
  obtain ⟨s,low,bits,_⟩ := fill_zero_list off (liveNames rows) z ternary
  let a := fun v => decide (s v = 1)
  have decode (v : Nat) (live : v ∈ liveNames rows) : integerSpin (a v) = s v := by
    rcases bits v live with h | h <;> simp [a,integerSpin,h]
  have same : integerQuadratic rows (fun v => integerSpin (a v)) = integerQuadratic rows s := by
    unfold integerQuadratic
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    change r.2*integerSpin (a r.1.1)*integerSpin (a r.1.2) = _
    rw [decode _ (Iteration.live_hit.mpr ⟨r,hr,.inl rfl⟩),decode _ (Iteration.live_hit.mpr ⟨r,hr,.inr rfl⟩)]
  exact ⟨a,(integer_quadratic_bool rows a).symm.trans_le (same.trans_le low)⟩

#print axioms round_zero_spins

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
