import AffineGateRows

/-! The ternary gate detector needs repeated variable supports. -/
namespace DistinctSupports

open Cslib.Logic.PL Finset
open SignedPropagationSubstitution (signedValue)

variable {V : Type} [DecidableEq V]

def support (c : Clause V) : Finset V := (c.map Prod.fst).toFinset

def DistinctThree (f : CNF V) : Prop :=
  (∀ c ∈ f, c.length = 3 ∧ (support c).card = 3) ∧
    ∀ c ∈ f, ∀ d ∈ f, support c = support d → c = d

theorem support_mem {c : Clause V} {v : V} :
    v ∈ support c ↔ ∃ l ∈ c, l.1 = v := by
  simp [support]

theorem support_mono {c d : Clause V} (h : c ⊆ d) : support c ⊆ support d := by
  intro v member
  obtain ⟨l, hl, same⟩ := support_mem.mp member
  exact support_mem.mpr ⟨l, h hl, same⟩

theorem support_triple (a b c : V) (p q r : Bool) :
    support [(a, p), (b, q), (c, r)] = {a, b, c} := by
  simp [support]

theorem card_pair (a b : V) : ({a, b} : Finset V).card ≤ 2 := by
  simpa using (card_insert_le a ({b} : Finset V))

private theorem supported_target {n : Nat} (f : CNF (Fin n)) (g : AffineGateRows.Gate n)
    (found : AffineGateRows.detects f g = true) (target : Clause (Fin n))
    (member : target ∈ AffineGateRows.clauses g) : ∃ c ∈ f, c ⊆ target := by
  obtain ⟨c, existsInF, checked⟩ := List.any_eq_true.mp (List.all_eq_true.mp found target member)
  exact ⟨c, existsInF, fun l present => by simpa using List.all_eq_true.mp checked l present⟩

theorem detects_false {n : Nat} (f : CNF (Fin n)) (structured : DistinctThree f)
    (g : AffineGateRows.Gate n) : AffineGateRows.detects f g = false := by
  cases found : AffineGateRows.detects f g
  · rfl
  · let a : Clause (Fin n) := [(g.left, true), (g.right, true), (g.output, signedValue false g.odd)]
    let b : Clause (Fin n) := [(g.left, true), (g.right, false), (g.output, signedValue true g.odd)]
    have aMem : a ∈ AffineGateRows.clauses g := by simp [a, AffineGateRows.clauses]
    have bMem : b ∈ AffineGateRows.clauses g := by simp [b, AffineGateRows.clauses]
    obtain ⟨c, presentC, coverA⟩ := supported_target f g found a aMem
    obtain ⟨d, presentD, coverB⟩ := supported_target f g found b bMem
    let vs : Finset (Fin n) := {g.left, g.right, g.output}
    have aSupp : support a = vs := support_triple _ _ _ _ _ _
    have bSupp : support b = vs := support_triple _ _ _ _ _ _
    have upper : vs.card ≤ 3 :=
      (card_insert_le g.left {g.right, g.output}).trans
        (Nat.add_le_add_right (card_pair g.right g.output) 1)
    have cIn : support c ⊆ vs := aSupp ▸ support_mono coverA
    have dIn : support d ⊆ vs := bSupp ▸ support_mono coverB
    have cSize := (structured.1 c presentC).2
    have dSize := (structured.1 d presentD).2
    have cEq := eq_of_subset_of_card_le cIn (by rw [cSize]; exact upper)
    have dEq := eq_of_subset_of_card_le dIn (by rw [dSize]; exact upper)
    have same := structured.2 c presentC d presentD (cEq.trans dEq.symm)
    have lower : 3 ≤ vs.card := cSize ▸ card_le_card cIn
    have leftApart : g.right ≠ g.left := by
      intro eq
      have small : vs.card ≤ 2 := by simpa [vs, eq] using card_pair g.left g.output
      omega
    have outputApart : g.right ≠ g.output := by
      intro eq
      have small : vs.card ≤ 2 := by simpa [vs, eq] using card_pair g.left g.output
      omega
    have seen : g.right ∈ support c := by
      rw [cEq]
      simp [vs]
    obtain ⟨⟨v, bit⟩, litC, value⟩ := support_mem.mp seen
    change v = g.right at value
    subst v
    have yes := coverA litC
    have no := coverB (same ▸ litC)
    have trueBit : bit = true := by simpa [a, leftApart, outputApart] using yes
    have falseBit : bit = false := by simpa [b, leftApart, outputApart] using no
    simp [trueBit] at falseBit

theorem extraction_empty {n : Nat} (f : CNF (Fin n)) (structured : DistinctThree f) :
    AffineGateRows.extract f = [] := by
  simp [AffineGateRows.extract, detects_false f structured]

end DistinctSupports

#print axioms DistinctSupports.detects_false
#print axioms DistinctSupports.extraction_empty
