import ResidualPhaseProfiles
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A path of overlapping two-phase constraints has a large flat phase cover. -/
namespace CanonicalResidual.PhaseProfiles.PathLower

open scoped BigOperators

def Path {n : Nat} (a : Fin (n+1) → Bool) : Prop :=
  ∀ e : Fin n, a e.castSucc = false ∨ a e.succ = false

def Local {X B P : Type} (block : X → B) (accept : P → B → (X → Bool) → Prop) : Prop :=
  ∀ p b a c, (∀ x, block x = b → a x = c x) → (accept p b a ↔ accept p b c)

def Cover {X B P : Type} (accept : P → B → (X → Bool) → Prop) (a : X → Bool) : Prop :=
  ∃ p, ∀ b, accept p b a

private def picked {n : Nat} {M : Finset (Fin n)} (s : (↥M) → Bool) (i : ↥M) : Fin (n+1) :=
  if s i then i.1.castSucc else i.1.succ

private theorem picked_window {n : Nat} {M : Finset (Fin n)} (s : (↥M) → Bool) (i : ↥M) :
    i.1.val ≤ (picked s i).val ∧ (picked s i).val ≤ i.1.val + 1 := by
  cases h : s i <;> simp [picked,h]

private noncomputable def witness {n : Nat} {M : Finset (Fin n)} (s : (↥M) → Bool)
    (v : Fin (n+1)) : Bool := by
  classical
  exact decide (∃ i : ↥M, picked s i = v)

private theorem witness_true {n : Nat} {M : Finset (Fin n)} (s : (↥M) → Bool) (v : Fin (n+1)) :
    witness s v = true ↔ ∃ i : ↥M, picked s i = v := by
  classical
  simp [witness]

private def Spaced {n : Nat} (M : Finset (Fin n)) : Prop :=
  ∀ i j : ↥M, i.1.val % 3 = j.1.val % 3

private theorem close_eq {n : Nat} {M : Finset (Fin n)} (spaced : Spaced M) {i j : ↥M}
    (h₁ : i.1.val ≤ j.1.val + 2) (h₂ : j.1.val ≤ i.1.val + 2) : i = j := by
  have same := spaced i j
  apply Subtype.ext
  apply Fin.ext
  omega

private theorem witness_path {n : Nat} {M : Finset (Fin n)} (spaced : Spaced M)
    (s : (↥M) → Bool) : Path (witness s) := by
  intro e
  by_contra both
  have l : witness s e.castSucc = true := Bool.eq_true_of_not_eq_false (fun h => both (Or.inl h))
  have r : witness s e.succ = true := Bool.eq_true_of_not_eq_false (fun h => both (Or.inr h))
  obtain ⟨i,hi⟩ := (witness_true ..).mp l
  obtain ⟨j,hj⟩ := (witness_true ..).mp r
  obtain ⟨loI,hiI⟩ := picked_window s i
  obtain ⟨loJ,hiJ⟩ := picked_window s j
  rw [hi] at loI hiI
  rw [hj] at loJ hiJ
  simp only [Fin.val_castSucc,Fin.val_succ] at loI hiI loJ hiJ
  have same := close_eq spaced (i := i) (j := j) (by omega) (by omega)
  have bad := congrArg Fin.val (hi.symm.trans ((congrArg (picked s) same).trans hj))
  simp at bad

private theorem witness_left {n : Nat} {M : Finset (Fin n)} (spaced : Spaced M)
    (s : (↥M) → Bool) (i : ↥M) : witness s i.1.castSucc = s i := by
  apply Bool.eq_iff_iff.mpr
  rw [witness_true]
  constructor
  · rintro ⟨j,found⟩
    obtain ⟨lo,hi⟩ := picked_window s j
    rw [found] at lo hi
    simp only [Fin.val_castSucc] at lo hi
    have same := close_eq spaced (i := j) (j := i) (by omega) (by omega)
    subst j
    cases h : s i
    · have bad := congrArg Fin.val found
      simp [picked,h] at bad
    · rfl
  · intro h
    exact ⟨i,by simp [picked,h]⟩

private theorem witness_right {n : Nat} {M : Finset (Fin n)} (spaced : Spaced M)
    (s : (↥M) → Bool) (i : ↥M) : witness s i.1.succ = !(s i) := by
  apply Bool.eq_iff_iff.mpr
  rw [witness_true]
  constructor
  · rintro ⟨j,found⟩
    obtain ⟨lo,hi⟩ := picked_window s j
    rw [found] at lo hi
    simp only [Fin.val_succ] at lo hi
    have same := close_eq spaced (i := j) (j := i) (by omega) (by omega)
    subst j
    cases h : s i
    · rfl
    · have bad := congrArg Fin.val found
      simp [picked,h] at bad
  · intro h
    have off : s i = false := by cases h₀ : s i <;> simp_all
    exact ⟨i,by simp [picked,off]⟩

private theorem one_phase_cannot_mix {n : Nat} {B P : Type} [DecidableEq B]
    {block : Fin (n+1) → B} {accept : P → B → (Fin (n+1) → Bool) → Prop}
    (locality : Local block accept) (sound : ∀ a, Cover accept a → Path a)
    {p : P} {e : Fin n} (cross : block e.castSucc ≠ block e.succ)
    {a b : Fin (n+1) → Bool} (first : ∀ j, accept p j a) (second : ∀ j, accept p j b)
    (left : a e.castSucc = true) (right : b e.succ = true) : False := by
  let chosen := block e.castSucc
  let mixed (v : Fin (n+1)) := if block v = chosen then a v else b v
  have model : Cover accept mixed := by
    refine ⟨p,fun j => ?_⟩
    by_cases h : j = chosen
    · exact (locality p j a mixed (fun x hx => by simp [mixed,hx,h])).mp (first j)
    · exact (locality p j b mixed (fun x hx => by simp [mixed,hx,h])).mp (second j)
  have both := sound mixed model e
  simp [mixed,chosen,left,right,Ne.symm cross] at both

theorem phase_count_of_cuts {n : Nat} {B P : Type} [DecidableEq B] [Fintype P]
    (block : Fin (n+1) → B) (accept : P → B → (Fin (n+1) → Bool) → Prop)
    (locality : Local block accept) (exactForm : ∀ a, Cover accept a ↔ Path a)
    (M : Finset (Fin n)) (spaced : Spaced M)
    (cuts : ∀ i : ↥M, block i.1.castSucc ≠ block i.1.succ) :
    2^M.card ≤ Fintype.card P := by
  classical
  have offered (s : (↥M) → Bool) := (exactForm (witness s)).mpr (witness_path spaced s)
  let phaseOf (s : (↥M) → Bool) : P := (offered s).choose
  have inj : Function.Injective phaseOf := by
    intro s t same
    funext i
    have first := (offered s).choose_spec
    have second : ∀ j, accept (phaseOf s) j (witness t) := same.symm ▸ (offered t).choose_spec
    have deny {a b : Fin (n+1) → Bool}
        (h₁ : ∀ j, accept (phaseOf s) j a) (h₂ : ∀ j, accept (phaseOf s) j b)
        (hL : a i.1.castSucc = true) (hR : b i.1.succ = true) : False :=
      one_phase_cannot_mix locality (fun a h => (exactForm a).mp h) (cuts i) h₁ h₂ hL hR
    cases hs : s i <;> cases ht : t i
    · rfl
    · exact (deny second first ((witness_left spaced ..).trans ht)
        (by rw [witness_right spaced,hs]; rfl)).elim
    · exact (deny first second ((witness_left spaced ..).trans hs)
        (by rw [witness_right spaced,ht]; rfl)).elim
    · rfl
  simpa using Fintype.card_le_of_injective phaseOf inj

private def crossing {n : Nat} {B : Type} [DecidableEq B] (block : Fin (n+1) → B) : Finset (Fin n) :=
  Finset.univ.filter fun e => block e.castSucc ≠ block e.succ

private theorem block_count {n : Nat} {B : Type} [DecidableEq B] (block : Fin (n+1) → B) :
    ((Finset.univ : Finset (Fin (n+1))).image block).card ≤ (crossing block).card + 1 := by
  classical
  let image := (Finset.univ : Finset (Fin (n+1))).image block
  let fiber (c : B) := Finset.univ.filter (fun i : Fin (n+1) => block i = c)
  have nonempty (c : ↥image) : (fiber c.1).Nonempty := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp c.2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
  let last (c : ↥image) := (fiber c.1).max' (nonempty c)
  have proper (c : ↥image) : block (last c) = c.1 :=
    (Finset.mem_filter.mp (Finset.max'_mem (fiber c.1) (nonempty c))).2
  let target := insert (Fin.last n) ((crossing block).map Fin.castSuccEmb)
  have inside (c : ↥image) : last c ∈ target := by
    by_cases atEnd : last c = Fin.last n
    · exact Finset.mem_insert.mpr (.inl atEnd)
    · have smaller : (last c).val < n := by
        have top : (last c).val ≤ n := Nat.le_of_lt_succ (last c).isLt
        have other : (last c).val ≠ n := fun same => atEnd (Fin.ext same)
        omega
      let t : Fin n := ⟨(last c).val,smaller⟩
      have left : t.castSucc = last c := rfl
      have cross : block t.castSucc ≠ block t.succ := by
        intro same
        have mem : t.succ ∈ fiber c.1 := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,same.symm.trans (left ▸ proper c)⟩
        have bound : t.succ ≤ last c := Finset.le_max' _ _ mem
        exact (not_le_of_gt (left ▸ Fin.castSucc_lt_succ (i := t))) bound
      exact Finset.mem_insert.mpr (.inr (Finset.mem_map.mpr
        ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross⟩,left⟩))
  let put (c : ↥image) : ↥target := ⟨last c,inside c⟩
  have inj : Function.Injective put := by
    intro x y same
    apply Subtype.ext
    exact (proper x).symm.trans ((congrArg (fun c : ↥target => block c.1) same).trans (proper y))
  have count := Fintype.card_le_of_injective put inj
  simp only [Fintype.card_coe] at count
  exact count.trans ((Finset.card_insert_le _ _).trans (by simp))

private def residue {n : Nat} (e : Fin n) : Fin 3 := ⟨e.val % 3,Nat.mod_lt _ (by decide)⟩

private theorem many_spaced {n : Nat} (S : Finset (Fin n)) :
    ∃ M ⊆ S, Spaced M ∧ S.card ≤ 3 * M.card := by
  let size (j : Fin 3) := (S.filter fun e => residue e = j).card
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) size
    ⟨0,Finset.mem_univ _⟩
  let M := S.filter fun e => residue e = j
  have count : S.card = ∑ d : Fin 3, size d :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  refine ⟨M,Finset.filter_subset ..,fun a b => ?_,?_⟩
  · have eq := ((Finset.mem_filter.mp a.2).2).trans ((Finset.mem_filter.mp b.2).2).symm
    exact congrArg Fin.val eq
  · rw [count]
    calc
      _ ≤ ∑ _ : Fin 3, size j := Finset.sum_le_sum (fun _ h => maximal _ h)
      _ = 3 * M.card := by simp [size,M]

/-- With fixed block size, any exact single common phase list can grow exponentially. -/
theorem bounded_blocks_phase_lower {n k : Nat} {B P : Type} [DecidableEq B] [Fintype P]
    (block : Fin (n+1) → B) (accept : P → B → (Fin (n+1) → Bool) → Prop)
    (small : ∀ b, ((Finset.univ : Finset (Fin (n+1))).filter (fun i => block i = b)).card ≤ k)
    (locality : Local block accept) (exactForm : ∀ a, Cover accept a ↔ Path a) :
    ∃ r : Nat, n+1 ≤ k*(3*r+1) ∧ 2^r ≤ Fintype.card P := by
  let keys := (Finset.univ : Finset (Fin (n+1))).image block
  let edges := crossing block
  have count : n+1 = ∑ b ∈ keys, ((Finset.univ : Finset (Fin (n+1))).filter (fun i => block i = b)).card := by
    have splits := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (n+1)))) (t := keys)
      (f := block) (fun _ h => Finset.mem_image_of_mem _ h)
    simpa only [Finset.card_univ,Fintype.card_fin] using splits
  have byBlocks : n+1 ≤ k * keys.card := by
    rw [count]
    calc
      _ ≤ ∑ _ ∈ keys, k := Finset.sum_le_sum (fun b _ => small b)
      _ = k * keys.card := by simp [Nat.mul_comm]
  obtain ⟨M,cut,spaced,large⟩ := many_spaced edges
  refine ⟨M.card,?_ ,phase_count_of_cuts block accept locality exactForm M spaced
    (fun i => (Finset.mem_filter.mp (cut i.2)).2)⟩
  exact byBlocks.trans (Nat.mul_le_mul_left k ((block_count block).trans (Nat.add_le_add_right large 1)))

end CanonicalResidual.PhaseProfiles.PathLower

#print axioms CanonicalResidual.PhaseProfiles.PathLower.bounded_blocks_phase_lower
