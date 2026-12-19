import ResidualParityMajorityCover
import AffinePivotDefect
import Mathlib.Data.Finset.Max

/-! Pointwise-multiplicatively closed binary subspaces have disjoint-support bases. -/
namespace CanonicalResidual.AffineBinaryCover

open ParityMajorityCover (BitField Vector)
open AffinePivotDefect (bit_cases)
open Module
open scoped BigOperators

set_option maxHeartbeats 2900000
set_option maxRecDepth 13000

variable {ι : Type} [Fintype ι]

abbrev Space (ι : Type) := Submodule BitField (Vector ι)

def MulClosed (W : Space ι) : Prop := ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W

def Blocks (s : Finset (Vector ι)) : Prop :=
  (∀ x ∈ s, x ≠ 0) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x * y = 0

abbrev span (s : Finset (Vector ι)) : Space ι :=
  Submodule.span BitField (s : Set (Vector ι))

private theorem bit_square (b : BitField) : b * b = b :=
  (show ∀ x : BitField, x * x = x by decide) b

omit [Fintype ι] in
theorem mul_span {s : Set (Vector ι)} {W : Space ι}
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ W)
    {x y : Vector ι} (hx : x ∈ Submodule.span BitField s) (hy : y ∈ Submodule.span BitField s) :
    x * y ∈ W := by
  apply Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ W) _ _ _ _ _ _ _ hx hy
  · exact fun a b ha hb => h a ha b hb
  · exact fun b _ => by simpa only [zero_mul] using W.zero_mem
  · exact fun a _ => by simpa only [mul_zero] using W.zero_mem
  · intro a b c _ _ _ ha hb
    rw [add_mul]
    exact W.add_mem ha hb
  · intro a b c _ _ _ hb hc
    rw [mul_add]
    exact W.add_mem hb hc
  · intro r a b _ _ h'
    rw [smul_mul_assoc]
    exact W.smul_mem r h'
  · intro r a b _ _ h'
    rw [mul_smul_comm]
    exact W.smul_mem r h'

theorem span_closed {s : Finset (Vector ι)} (h : Blocks s) : MulClosed (span s) := by
  intro x hx y hy
  apply mul_span _ hx hy
  intro a ha b hb
  by_cases eq : a = b
  · subst b
    rw [show a * a = a from funext fun i => bit_square (a i)]
    exact Submodule.subset_span ha
  · rw [h.2 a ha b hb eq]
    exact (span s).zero_mem

private theorem has_one {x : Vector ι} (h : x ≠ 0) : ∃ i, x i = 1 := by
  by_contra! miss
  apply h
  funext i
  exact (bit_cases (x i)).resolve_right (miss i)

theorem blocks_independent {s : Finset (Vector ι)} (h : Blocks s) :
    LinearIndependent BitField (fun v : ↥s => v.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g total v
  obtain ⟨i,one⟩ := has_one (h.1 v.val v.property)
  have atIndex := congrFun total i
  rw [Finset.sum_apply] at atIndex
  change (∑ u : ↥s, g u * u.val i) = 0 at atIndex
  rw [Finset.sum_eq_single v] at atIndex
  · simpa only [one,mul_one] using atIndex
  · intro u _ diff
    have nz : u.val ≠ v.val := fun eq => diff (Subtype.ext eq)
    have orth := congrFun (h.2 u.val u.property v.val v.property nz) i
    change u.val i * v.val i = 0 at orth
    rw [one,mul_one] at orth
    rw [orth,mul_zero]
  · simp

theorem span_rank {s : Finset (Vector ι)} (h : Blocks s) :
    finrank BitField (span s) = s.card := by
  have e : Set.range (fun v : ↥s => v.val) = (s : Set (Vector ι)) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have rank := finrank_span_eq_card (blocks_independent h)
  rw [e,Fintype.card_coe] at rank
  exact rank

private noncomputable def support (x : Vector ι) : Finset ι := by
  classical exact Finset.univ.filter fun i => x i ≠ 0

@[simp] private theorem mem_support {i : ι} {x : Vector ι} : i ∈ support x ↔ x i ≠ 0 := by
  classical simp [support]

private theorem product_support (x y : Vector ι) : support (x * y) ⊆ support x := by
  intro i h
  have nz : (x * y) i ≠ 0 := mem_support.mp h
  change x i * y i ≠ 0 at nz
  exact mem_support.mpr fun hx => nz (by rw [hx,zero_mul])

private theorem block_step (W : Space ι) (closed : MulClosed W)
    (nonzero : ∃ z ∈ W, z ≠ 0) :
    ∃ z ∈ W, ∃ i, z i = 1 ∧ ∀ x ∈ W, x i = 0 → z * x = 0 := by
  classical
  let candidates := Finset.univ.filter fun x : Vector ι => x ∈ W ∧ x ≠ 0
  obtain ⟨a,ha,nza⟩ := nonzero
  have some : candidates.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,nza⟩⟩
  obtain ⟨z,hz,minimum⟩ := Finset.exists_min_image candidates (fun x => (support x).card) some
  obtain ⟨inW,zne⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨i,zi⟩ := has_one zne
  refine ⟨z,inW,i,zi,fun x hx xi => ?_⟩
  by_contra bad
  have meetW := closed z inW x hx
  have bound := minimum (z*x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,meetW,bad⟩)
  have absent : i ∉ support (z*x) := by
    simp [mem_support,Pi.mul_apply,xi]
  have present : i ∈ support z := by rw [mem_support,zi]; exact one_ne_zero
  have proper : support (z*x) ⊂ support z :=
    (Finset.ssubset_iff_subset_ne).mpr ⟨product_support _ _,fun eq => absent (eq.symm ▸ present)⟩
  exact (Nat.not_le_of_lt (Finset.card_lt_card proper)) bound

theorem exists_blocks (W : Space ι) (closed : MulClosed W) :
    ∃ s : Finset (Vector ι), Blocks s ∧ span s = W := by
  classical
  suffices ∀ n (U : Space ι), finrank BitField U = n → MulClosed U →
      ∃ s : Finset (Vector ι), Blocks s ∧ span s = U from this _ W rfl closed
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U dim stable
    by_cases live : ∃ z ∈ U, z ≠ 0
    · obtain ⟨z,hz,i,zi,vanish⟩ := block_step U stable live
      let K := U ⊓ LinearMap.ker (LinearMap.proj i : Vector ι →ₗ[BitField] BitField)
      have atK (x : Vector ι) : x ∈ K ↔ x ∈ U ∧ x i = 0 := Iff.rfl
      have outside : z ∉ K := fun h => one_ne_zero (zi.symm.trans ((atK z).mp h).2)
      have smaller : K < U := lt_of_le_not_ge inf_le_left (fun h => outside (h hz))
      have drop : finrank BitField K < n := dim ▸ Submodule.finrank_lt_finrank_of_lt smaller
      have keep : MulClosed K := by
        intro a ha b hb
        obtain ⟨au,az⟩ := (atK a).mp ha
        refine (atK _).mpr ⟨stable a au b ((atK b).mp hb).1,?_⟩
        change a i * b i = 0
        rw [az,zero_mul]
      obtain ⟨s,bs,eqK⟩ := ih _ drop K rfl keep
      have inK (x : Vector ι) (hx : x ∈ s) : x ∈ K := eqK ▸ Submodule.subset_span hx
      refine ⟨insert z s,⟨?_,?_⟩,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · intro eq
          have same := congrFun eq i
          exact one_ne_zero (zi.symm.trans same)
        · exact bs.1 x h
      · intro x hx y hy diff
        rcases Finset.mem_insert.mp hx with rfl | xS <;> rcases Finset.mem_insert.mp hy with rfl | yS
        · exact (diff rfl).elim
        · exact vanish y ((atK y).mp (inK y yS)).1 ((atK y).mp (inK y yS)).2
        · rw [mul_comm]
          exact vanish x ((atK x).mp (inK x xS)).1 ((atK x).mp (inK x xS)).2
        · exact bs.2 x xS y yS diff
      · apply le_antisymm
        · apply Submodule.span_le.mpr
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | next
          · exact hz
          · exact smaller.le (inK x next)
        · intro x hx
          have incl : K ≤ span (insert z s) := by
            rw [← eqK]
            exact Submodule.span_mono fun y hy => Finset.mem_insert_of_mem hy
          rcases bit_cases (x i) with zero | one
          · exact incl ((atK x).mpr ⟨hx,zero⟩)
          · have diff : x - z ∈ K := by
              refine (atK _).mpr ⟨U.sub_mem hx hz,?_⟩
              change x i - z i = 0
              rw [one,zi,sub_self]
            have plus := (span (insert z s)).add_mem (incl diff) (Submodule.subset_span (Finset.mem_insert_self z s))
            simpa only [sub_add_cancel] using plus
    · have empty : U = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        change x = 0
        by_contra h
        exact live ⟨x,hx,h⟩
      refine ⟨∅,by simp [Blocks],?_⟩
      simp [span,empty]

end CanonicalResidual.AffineBinaryCover
