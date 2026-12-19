import ResidualBinaryBasis

/-! Two distinct one-bit repairs force a particular clause in every exact binary representation. -/
namespace CanonicalResidual.BinaryBasis

open Cslib.Logic.PL

theorem required_literal {r : Clause Nat} {a b : Nat → Bool} {x : Nat}
    (bad : r.eval a = false) (good : r.eval b = true)
    (agrees : ∀ v, v ≠ x → b v = a v) : (x,Bool.not (a x)) ∈ r := by
  obtain ⟨⟨v,s⟩,hr,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
  have no : a v ≠ s := by
    intro h
    exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hr,h⟩))
  have name : v = x := by
    by_contra diff
    exact no ((agrees v diff).symm.trans yes)
  subst v
  have sign : s = Bool.not (a x) := by
    cases hs : s <;> cases ha : a x <;> simp_all
  exact sign ▸ hr

theorem repairs_force_clause {g : CNF Nat} (wide : Binary g) {a b c : Nat → Bool} {x y : Nat}
    (apart : x ≠ y) (bad : g.eval a = false) (first : g.eval b = true) (second : g.eval c = true)
    (left : ∀ v, v ≠ x → b v = a v) (right : ∀ v, v ≠ y → c v = a v) :
    ∃ r ∈ g, r = [(x,Bool.not (a x)),(y,Bool.not (a y))] ∨
      r = [(y,Bool.not (a y)),(x,Bool.not (a x))] := by
  have failing : ∃ r ∈ g, r.eval a = false := by
    by_contra no
    apply Bool.false_ne_true (bad.symm.trans ?_)
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases value : r.eval a with
    | false => exact (no ⟨r,hr,value⟩).elim
    | true => rfl
  obtain ⟨r,hr,fail⟩ := failing
  have hx := required_literal fail ((CNF.eval_eq_true_iff ..).mp first r hr) left
  have hy := required_literal fail ((CNF.eval_eq_true_iff ..).mp second r hr) right
  have different : (x,Bool.not (a x)) ≠ (y,Bool.not (a y)) :=
    fun h => apart (congrArg Prod.fst h)
  refine ⟨r,hr,?_⟩
  have width := wide r hr
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨m,rest⟩⟩⟩
  · simp at hx
  · simp only [List.mem_singleton] at hx hy
    exact (different (hx.trans hy.symm)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with hl | hk <;> rcases hy with hr | hs
    · exact (different (hl.trans hr.symm)).elim
    · exact Or.inl (by rw [← hl,← hs])
    · exact Or.inr (by rw [← hk,← hr])
    · exact (different (hk.trans hs.symm)).elim
  · simp at width

/-- Each distinct variable pair admitting these repairs needs a different binary clause. -/
theorem repair_pairs_lower_bound {g : CNF Nat} (wide : Binary g) (pairs : Finset (Finset Nat))
    (repairs : ∀ s ∈ pairs, ∃ x y : Nat, x ≠ y ∧ s = {x,y} ∧
      ∃ a : Nat → Bool, g.eval a = false ∧
        g.eval (Function.update a x (Bool.not (a x))) = true ∧
        g.eval (Function.update a y (Bool.not (a y))) = true) :
    pairs.card ≤ g.length := by
  let support (r : Clause Nat) := (r.map Prod.fst).toFinset
  have within : pairs ⊆ (g.map support).toFinset := by
    intro s hs
    obtain ⟨x,y,apart,rfl,a,bad,left,right⟩ := repairs s hs
    obtain ⟨r,hr,shape⟩ := repairs_force_clause wide apart bad left right
      (fun v hv => Function.update_of_ne hv ..) (fun v hv => Function.update_of_ne hv ..)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨r,hr,?_⟩
    rcases shape with rfl | rfl
    · simp [support]
    · simp [support,Finset.pair_comm]
  exact (Finset.card_le_card within).trans (by simpa using List.toFinset_card_le (g.map support))

end CanonicalResidual.BinaryBasis

#print axioms CanonicalResidual.BinaryBasis.repairs_force_clause
#print axioms CanonicalResidual.BinaryBasis.repair_pairs_lower_bound
