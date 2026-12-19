import ResidualNAEChainSaturate
import SupportBlindNative

/-! Ternary complementary pairs have an order-independent obstruction. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL DistinctSupports

def Covers (f : CNF Nat) (r : Clause Nat) : Prop := ∃ c ∈ f, c ⊆ r

def TernaryPairFree (f : CNF Nat) : Prop :=
  ∀ r : Clause Nat, r.length ≤ 3 → ¬ (Covers f r ∧ Covers f (r.map NAEChain.negate))

theorem pairFree_of_clause_views {f g : CNF Nat} (free : TernaryPairFree f)
    (views : ∀ c ∈ g, ∃ d ∈ f, d ⊆ c) : TernaryPairFree g := by
  have liftCover {r : Clause Nat} (cover : Covers g r) : Covers f r := by
    obtain ⟨c, hc, cSub⟩ := cover
    obtain ⟨d, hd, dSub⟩ := views c hc
    exact ⟨d, hd, fun _ h => cSub (dSub h)⟩
  intro r width found
  exact free r width ⟨liftCover found.1, liftCover found.2⟩

private theorem support_negated (r : Clause Nat) : support (r.map NAEChain.negate) = support r := by
  simp [support, List.map_map, Function.comp_def, NAEChain.negate]

theorem pairFree_of_distinct {f : CNF Nat} (shape : DistinctThree f) : TernaryPairFree f := by
  intro r width found
  obtain ⟨c, hc, cSub⟩ := found.1
  obtain ⟨d, hd, dSub⟩ := found.2
  have belowLength : (support r).card ≤ r.length := by
    simpa [support] using List.toFinset_card_le (r.map Prod.fst)
  have cSize := (shape.1 c hc).2
  have dSize := (shape.1 d hd).2
  have cNames := Finset.eq_of_subset_of_card_le (support_mono cSub)
    (show (support r).card ≤ (support c).card by omega)
  have dNames := Finset.eq_of_subset_of_card_le (support_mono dSub)
    (show (support (r.map NAEChain.negate)).card ≤ (support d).card by
      rw [support_negated]
      omega)
  rw [support_negated] at dNames
  have same := shape.2 c hc d hd (cNames.trans dNames.symm)
  have three : 3 ≤ r.length := by rw [← cNames, cSize] at belowLength; exact belowLength
  obtain ⟨⟨x, p⟩, ⟨y, q⟩, ⟨z, s⟩, rest, rfl⟩ := NAEChain.three_prefix r three
  have empty : rest = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at width
    omega
  subst rest
  have names : ({x, y, z} : Finset Nat).card = 3 := by
    rw [← support_triple x y z p q s, ← cNames, cSize]
  have xy : x ≠ y := by
    intro eq
    have small := card_pair y z
    rw [eq, Finset.insert_idem] at names
    omega
  have xz : x ≠ z := by
    intro eq
    have small := card_pair y z
    have redundant : insert x ({y,z} : Finset Nat) = {y,z} :=
      Finset.insert_eq_of_mem (by simp [eq])
    change (insert x ({y,z} : Finset Nat)).card = 3 at names
    rw [redundant] at names
    omega
  have xIn : x ∈ support c := by rw [cNames, support_triple]; simp
  obtain ⟨⟨v, bit⟩, hl, e⟩ := support_mem.mp xIn
  change v = x at e
  subst v
  have sign : bit = p := by simpa [xy, xz] using cSub hl
  have flipped : bit = !p := by
    have inOther : (x, bit) ∈ d := same ▸ hl
    simpa [NAEChain.negate, xy, xz] using dSub inOther
  cases p <;> simp_all

theorem no_covered_chain {f : CNF Nat} (free : TernaryPairFree f) (p : Executable.Input)
    (long : 3 ≤ p.1.length) : ¬ ∀ r ∈ Executable.print p, Covers f r := by
  intro covered
  let r := Executable.atIndex p 0
  have zero : 0 ∈ List.range (p.1.length - 2) := List.mem_range.mpr (by omega)
  have hit : ∀ c ∈ NAEChain.pair r, c ∈ Executable.print p :=
    fun _ hc => List.mem_flatMap.mpr ⟨0, zero, hc⟩
  apply free r (Nat.le_refl 3)
  exact ⟨covered r (hit r (by simp [NAEChain.pair])),
    covered _ (hit _ (by simp [NAEChain.pair]))⟩

theorem locate_none_of_pairFree {f : CNF Nat} (free : TernaryPairFree f) : locate f = none := by
  cases h : locate f with
  | none => rfl
  | some c =>
    obtain ⟨large, printed, _⟩ := valid_parts (locate_valid h)
    change 14 ≤ c.2 at large
    have side : 2 * c.2 ≤ c.2 * c.2 := Nat.mul_le_mul_right _ (by omega)
    have length_eq := recover_length (fragment (f,c)) c.2 large
    have long : 3 ≤ (boundary (f,c)).length := by
      change 3 ≤ (recover (fragment (f,c)) c.2).length
      rw [length_eq, pow_two]
      omega
    exfalso
    apply no_covered_chain free (boundary (f,c), oldBase (f,c)) long
    intro r hr
    rw [← printed] at hr
    exact ⟨r, List.mem_of_mem_drop (List.mem_of_mem_take hr), fun _ hl => hl⟩

theorem prepare_eq_of_pairFree {f : CNF Nat} (free : TernaryPairFree f) : prepare f = f := by
  have step : rewrite f = f := by simp [rewrite, locate_none_of_pairFree free]
  have iterates (n : Nat) : rewrite^[n] f = f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step]
  rw [prepare_eq, saturate, iterates]

def pairFootprint (c d : Clause Nat) : Clause Nat := (c ++ d.map NAEChain.negate).dedup

@[simp] private theorem negate_negate (l : Literal Nat) :
    NAEChain.negate (NAEChain.negate l) = l := by
  rcases l with ⟨v, bit⟩
  simp [NAEChain.negate]

theorem pairFootprint_small (c d : Clause Nat) :
    (pairFootprint c d).length ≤ 3 ↔
      ∃ r : Clause Nat, r.length ≤ 3 ∧ c ⊆ r ∧ d ⊆ r.map NAEChain.negate := by
  constructor
  · intro small
    refine ⟨pairFootprint c d, small, ?_, ?_⟩
    · intro l hl
      simp [pairFootprint, hl]
    · intro l hl
      apply List.mem_map.mpr
      have flipped : NAEChain.negate l ∈ d.map NAEChain.negate := List.mem_map_of_mem hl
      exact ⟨NAEChain.negate l, by simp [pairFootprint, flipped], negate_negate l⟩
  · rintro ⟨r, width, cSub, dSub⟩
    have sub : (pairFootprint c d).toFinset ⊆ r.toFinset := by
      intro l hl
      simp only [pairFootprint, List.mem_toFinset, List.mem_dedup, List.mem_append] at hl
      apply List.mem_toFinset.mpr
      rcases hl with hc | hd
      · exact cSub hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        obtain ⟨y, hy, same⟩ := List.mem_map.mp (dSub hx)
        rw [← same, negate_negate]
        exact hy
    have bound := (Finset.card_le_card sub).trans ((List.toFinset_card_le r).trans width)
    have distinct : (pairFootprint c d).Nodup := List.nodup_dedup _
    rwa [List.toFinset_card_of_nodup distinct] at bound

def shortPair (c d : Clause Nat) : Bool := decide ((pairFootprint c d).length ≤ 3)

def pairPresent (f : CNF Nat) : Bool := f.any fun c => f.any (shortPair c)

theorem pairPresent_false_iff (f : CNF Nat) : pairPresent f = false ↔ TernaryPairFree f := by
  have hit : pairPresent f = true ↔
      ∃ c ∈ f, ∃ d ∈ f, (pairFootprint c d).length ≤ 3 := by
    simp [pairPresent, List.any_eq_true, shortPair]
  constructor
  · intro no r width found
    obtain ⟨c, hc, cSub⟩ := found.1
    obtain ⟨d, hd, dSub⟩ := found.2
    have yes := hit.mpr ⟨c, hc, d, hd, (pairFootprint_small c d).mpr ⟨r, width, cSub, dSub⟩⟩
    simp [no] at yes
  · intro free
    cases result : pairPresent f
    · rfl
    · obtain ⟨c, hc, d, hd, small⟩ := hit.mp result
      obtain ⟨r, width, cSub, dSub⟩ := (pairFootprint_small c d).mp small
      exact (free r width ⟨⟨c, hc, cSub⟩, ⟨d, hd, dSub⟩⟩).elim

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.pairFree_of_clause_views
#print axioms CanonicalResidual.NAEChain.Rewrite.pairFree_of_distinct
#print axioms CanonicalResidual.NAEChain.Rewrite.no_covered_chain
#print axioms CanonicalResidual.NAEChain.Rewrite.prepare_eq_of_pairFree
#print axioms CanonicalResidual.NAEChain.Rewrite.pairFootprint_small
#print axioms CanonicalResidual.NAEChain.Rewrite.pairPresent_false_iff
