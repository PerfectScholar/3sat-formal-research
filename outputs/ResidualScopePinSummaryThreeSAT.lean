import ResidualScopePinSummaryOdd
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! The two colliding relations have succinct 3-CNF encodings with exactly one sign changed. -/
namespace CanonicalResidual.PinSummary

open Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators

abbrev Row (n : Nat) := Fin n → Bool

def rejectedClause {n : Nat} (bad : Row n) : Clause Nat :=
  (List.finRange n).map (fun i => (i.val,!bad i))

def guarded {n : Nat} (bad : Row n) (guard : Bool) : CNF Nat :=
  [[(n,guard)], (n,true) :: rejectedClause bad]

def encoded {n : Nat} (bad : Row n) (guard : Bool) : CNF Nat :=
  toThreeSAT (guarded bad guard)

def visible {n : Nat} (f : CNF Nat) : Set (Row n) :=
  {a | ∃ u : Nat → Bool, f.eval u = true ∧ ∀ i : Fin n, u (2*i.val) = a i}

theorem rejectedClause_exact {n : Nat} (bad : Row n) (a : Nat → Bool) :
    (rejectedClause bad).eval a = true ↔ (fun i : Fin n => a i.val) ≠ bad := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨lit,used,hit⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    intro equal
    have same : a i.val = bad i := congrFun equal i
    rw [same] at hit
    change bad i = !bad i at hit
    cases hb : bad i <;> simp [hb] at hit
  · intro different
    have one : ∃ i : Fin n, a i.val ≠ bad i := by
      by_contra no
      push Not at no
      exact different (funext no)
    obtain ⟨i,unequal⟩ := one
    refine ⟨(i.val,!bad i),List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩
    change a i.val = !bad i
    cases ha : a i.val <;> cases hb : bad i <;> simp_all

theorem guarded_exact {n : Nat} (bad : Row n) (guard : Bool) (a : Nat → Bool) :
    (guarded bad guard).eval a = true ↔
      a n = guard ∧ (guard = true ∨ (fun i : Fin n => a i.val) ≠ bad) := by
  simp only [guarded,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,Literal.eval_eq_true_iff,
    rejectedClause_exact]
  exact and_congr_right (fun fixed => by simp [fixed])

private theorem split_lifts_eval (f : CNF Nat) (a : Nat → Bool) (holds : f.eval a = true) :
    ∃ u : Nat → Bool, (toThreeSAT f).eval u = true ∧ ∀ i, u (2*i) = a i := by
  classical
  let w := f.to3CNFAssignment a
  let u := Function.extend splitVarToNat w (fun _ => false)
  have onImage (x : Nat ⊕ (Nat × Nat)) : u (splitVarToNat x) = w x :=
    splitVarToNat_injective.extend_apply w _ x
  refine ⟨u,?_,fun i => onImage (Sum.inl i)⟩
  rw [toThreeSAT,CNF.eval_relabel,show u ∘ splitVarToNat = w from funext onImage]
  exact CNF.eval_to3CNF_to3CNFAssignment holds

theorem visible_toThreeSAT_iff {n : Nat} (f : CNF Nat) (a : Row n) :
    a ∈ visible (toThreeSAT f) ↔ ∃ u : Nat → Bool, f.eval u = true ∧ ∀ i : Fin n, u i.val = a i := by
  constructor
  · rintro ⟨u,holds,agree⟩
    have split : f.to3CNF.eval (u ∘ splitVarToNat) = true := by
      simpa only [toThreeSAT,CNF.eval_relabel] using holds
    exact ⟨(u ∘ splitVarToNat) ∘ Sum.inl,CNF.eval_comp_inl_of_eval_to3CNF split,agree⟩
  · rintro ⟨u,holds,agree⟩
    obtain ⟨v,good,h⟩ := split_lifts_eval f u holds
    exact ⟨v,good,fun i => (h i.val).trans (agree i)⟩

theorem visible_encoded_iff {n : Nat} (bad a : Row n) (guard : Bool) :
    a ∈ visible (encoded bad guard) ↔ guard = true ∨ a ≠ bad := by
  rw [encoded,visible_toThreeSAT_iff]
  constructor
  · rintro ⟨u,holds,agree⟩
    have same : (fun i : Fin n => u i.val) = a := funext agree
    simpa only [same] using ((guarded_exact bad guard u).mp holds).2
  · intro side
    let a' : Nat → Bool := fun i => if small : i < n then a ⟨i,small⟩ else guard
    have atGuard : a' n = guard := by simp [a']
    have agree (i : Fin n) : a' i.val = a i := by simp [a',i.isLt]
    have same : (fun i : Fin n => a' i.val) = a := funext agree
    have source := (guarded_exact bad guard a').mpr ⟨atGuard,same.symm ▸ side⟩
    exact ⟨a',source,agree⟩

theorem visible_full {n : Nat} (a : Row n) : visible (n := n) (encoded a true) = Set.univ := by
  ext b
  simp [visible_encoded_iff]

theorem visible_drop {n : Nat} (a : Row n) : visible (encoded a false) = without a := by
  ext b
  simp [visible_encoded_iff,without]

theorem encoded_width {n : Nat} (a : Row n) (g : Bool) :
    ∀ c ∈ encoded a g, c.length ≤ 3 := by
  intro c used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  simpa using CNF.length_le_three_of_mem_to3CNF hd

theorem encoded_count {n : Nat} (a : Row n) (g : Bool) :
    (encoded a g).length = 1 + max 1 (n - 1) := by
  change ((guarded a g).to3CNF.map (Clause.relabel splitVarToNat)).length = _
  rw [List.length_map,CNF.length_to3CNF]
  simp [guarded,rejectedClause]

theorem single_polarity_change {n : Nat} (a : Row n) :
    ∃ body : CNF Nat, encoded a true = [(2*n,true)] :: body ∧
      encoded a false = [(2*n,false)] :: body := by
  exact ⟨(encoded a true).tail,rfl,rfl⟩

theorem succinct_collision {n : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (small : Fintype.card B + 1 < 2^n) :
    ∃ a : Row n,
      summary f (visible (encoded a true)) = summary f (visible (encoded a false)) ∧
      a ∈ visible (encoded a true) ∧ a ∉ visible (encoded a false) := by
  obtain ⟨a,same⟩ := cube_collision f (by simpa using small)
  refine ⟨a,?_,?_,?_⟩
  · simpa [visible_full,visible_drop] using same
  · simp [visible_full]
  · simp [visible_drop,without]

theorem projected_decoder_lower {n : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (read : AffineSubspace Field (B → Field) → Row n → Prop)
    (correct : ∀ g : CNF Nat, (∀ c ∈ g, c.length ≤ 3) →
      ∀ a, read (summary f (visible g)) a ↔ a ∈ visible g) :
    2^n - 1 ≤ Fintype.card B := by
  by_contra cut
  have small : Fintype.card B + 1 < 2^n := by omega
  obtain ⟨a,collide,yes,no⟩ := succinct_collision f small
  have hit := (correct (encoded a true) (encoded_width a true) a).mpr yes
  rw [collide] at hit
  exact no ((correct (encoded a false) (encoded_width a false) a).mp hit)

theorem odd_projected_decoder_lower {n : Nat} {B : Type} [Fintype B] (f : Row n → B → Bool)
    (read : Set (B → Bool) → Row n → Prop)
    (correct : ∀ g : CNF Nat, (∀ c ∈ g, c.length ≤ 3) →
      ∀ a, read (oddSummary f (visible g)) a ↔ a ∈ visible g) :
    2^n - 1 ≤ Fintype.card B := by
  by_contra cut
  have small : Fintype.card B + 1 < 2^n := by omega
  obtain ⟨a,collide,yes,no⟩ := succinct_collision (liftBits f) small
  have hit := (correct (encoded a true) (encoded_width a true) a).mpr yes
  rw [odd_summary_congr f collide] at hit
  exact no ((correct (encoded a false) (encoded_width a false) a).mp hit)

abbrev Monomial (n d : Nat) := {s : Finset (Fin n) // s ≠ ∅ ∧ s.card ≤ d}

def monomialFeatures (n d : Nat) : Features (Row n) (Monomial n d) :=
  fun a s => ∏ i ∈ s.val, encodeBit (a i)

theorem monomial_count_lt {n d : Nat} (under : d < n) :
    Fintype.card (Monomial n d) + 1 < 2^n := by
  let embed : Monomial n d → {s : Finset (Fin n) // s ≠ ∅} := fun s => ⟨s.val,s.property.1⟩
  have injective : Function.Injective embed := by
    intro s t eq
    apply Subtype.ext
    exact congrArg (fun x : {s : Finset (Fin n) // s ≠ ∅} => x.val) eq
  have size : (Finset.univ : Finset (Fin n)).card = n := by simp
  have nonempty : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    intro eq
    rw [eq,Finset.card_empty] at size
    omega
  let omitted : {s : Finset (Fin n) // s ≠ ∅} := ⟨Finset.univ,nonempty⟩
  have missing : omitted ∉ Set.range embed := by
    rintro ⟨s,eq⟩
    have eq' : s.val = Finset.univ := congrArg Subtype.val eq
    have within := s.property.2
    rw [eq',size] at within
    omega
  have bound := Fintype.card_lt_of_injective_of_notMem embed injective missing
  rw [indicator_count (∅ : Finset (Fin n)),Fintype.card_finset,Fintype.card_fin] at bound
  omega

theorem degree_below_full_collides {n d : Nat} (under : d < n) :
    ∃ a : Row n,
      summary (monomialFeatures n d) (visible (encoded a true)) =
        summary (monomialFeatures n d) (visible (encoded a false)) ∧
      a ∈ visible (encoded a true) ∧ a ∉ visible (encoded a false) :=
  succinct_collision (monomialFeatures n d) (monomial_count_lt under)

end CanonicalResidual.PinSummary
