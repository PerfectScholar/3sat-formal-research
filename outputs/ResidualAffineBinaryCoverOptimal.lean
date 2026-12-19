import ResidualAffineBinaryCoverBlocks

namespace CanonicalResidual.AffineBinaryCover

open ParityMajorityCover (BitField Vector)
open Module
open scoped BigOperators

set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

variable {ι : Type} [Fintype ι]

def majority (a b c : Vector ι) : Vector ι := a * b + a * c + b * c

def Stable (P : Vector ι → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → P (majority a b c)

def coset (L : Space ι) (t x : Vector ι) : Prop := x - t ∈ L

structure Optimal (L : Space ι) (s : Finset (Vector ι)) : Prop where
  blocks : Blocks s
  inside : ∀ x ∈ s, x ∈ L
  maximal : ∀ q : Finset (Vector ι), Blocks q → (∀ x ∈ q, x ∈ L) → q.card ≤ s.card

theorem exists_optimal (L : Space ι) : ∃ s : Finset (Vector ι), Optimal L s := by
  classical
  let options := (Finset.univ : Finset (Vector ι)).powerset.filter fun s =>
    Blocks s ∧ ∀ x ∈ s, x ∈ L
  have has : options.Nonempty := ⟨∅,by simp [options,Blocks]⟩
  obtain ⟨s,hs,greatest⟩ := Finset.exists_max_image options Finset.card has
  obtain ⟨bs,sub⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s,bs,sub,fun q hq hsub => greatest q ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ q),hq,hsub⟩

omit [Fintype ι] in
theorem span_inside {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s) :
    span s ≤ L := Submodule.span_le.mpr opt.inside

omit [Fintype ι] in
private theorem mul_shift (a b t : Vector ι) :
    (a - t) * (b - t) = majority a b t - t := by
  funext i
  have eq : ∀ x y z : BitField,
      (x - z) * (y - z) = x * y + x * z + y * z - z := by decide
  exact eq (a i) (b i) (t i)

omit [Fintype ι] in
private theorem majority_shift (a b c t : Vector ι) :
    majority (a+t) (b+t) (c+t) = majority a b c + t := by
  funext i
  have eq : ∀ x y z w : BitField,
      (x+w)*(y+w) + (x+w)*(z+w) + (y+w)*(z+w) = x*y + x*z + y*z + w := by decide
  exact eq (a i) (b i) (c i) (t i)

omit [Fintype ι] in
theorem stable_coset {W : Space ι} (closed : MulClosed W) (t : Vector ι) :
    Stable (coset W t) := by
  intro a b c ha hb hc
  have shift := majority_shift (a-t) (b-t) (c-t) t
  rw [sub_add_cancel,sub_add_cancel,sub_add_cancel] at shift
  change majority a b c - t ∈ W
  rw [shift,add_sub_cancel_right]
  exact W.add_mem (W.add_mem (closed _ ha _ hb) (closed _ ha _ hc)) (closed _ hb _ hc)

omit [Fintype ι] in
theorem translated_span_closed {L : Space ι} {base : Vector ι} {P : Vector ι → Prop}
    (sound : ∀ x, P x → coset L base x) (stable : Stable P) {t : Vector ι} (ht : P t) :
    let S := Submodule.span BitField {z : Vector ι | ∃ x, P x ∧ x-t = z}
    S ≤ L ∧ MulClosed S := by
  let T := {z : Vector ι | ∃ x, P x ∧ x-t = z}
  let S := Submodule.span BitField T
  refine ⟨Submodule.span_le.mpr ?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    have eq : (x-base)-(t-base) = x-t := by abel
    rw [← eq]
    exact L.sub_mem (sound _ hx) (sound _ ht)
  · intro x hx y hy
    apply mul_span _ hx hy
    rintro a ⟨u,hu,rfl⟩ b ⟨v,hv,rfl⟩
    exact Submodule.subset_span ⟨majority u v t,stable u v t hu hv ht,(mul_shift u v t).symm⟩

noncomputable def piece (P : Vector ι → Prop) : Finset (Vector ι) := by
  classical exact Finset.univ.filter P

@[simp] theorem mem_piece (P : Vector ι → Prop) (x : Vector ι) : x ∈ piece P ↔ P x := by
  classical simp [piece]

theorem piece_card_le {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s)
    (base : Vector ι) (P : Vector ι → Prop)
    (sound : ∀ x, P x → coset L base x) (stable : Stable P) :
    (piece P).card ≤ 2 ^ s.card := by
  classical
  by_cases occupied : (piece P).Nonempty
  · obtain ⟨t,ht⟩ := occupied
    let T := {z : Vector ι | ∃ x, P x ∧ x-t = z}
    let W := Submodule.span BitField T
    obtain ⟨inL,closed⟩ := translated_span_closed sound stable ((mem_piece _ _).mp ht)
    obtain ⟨q,hq,eq⟩ := exists_blocks W closed
    have fits : W ≤ L := inL
    have bound := opt.maximal q hq (by
      intro x hx
      apply fits
      rw [← eq]
      exact Submodule.subset_span hx)
    have dim : finrank BitField W ≤ s.card := by
      rw [← eq,span_rank hq]
      exact bound
    let : Fintype W := Fintype.ofFinite W
    let embed : (↥(piece P)) → W := fun x =>
      ⟨x.val - t,Submodule.subset_span ⟨x.val,(mem_piece _ _).mp x.property,rfl⟩⟩
    have distinct : Function.Injective embed := fun _ _ he =>
      Subtype.ext (sub_left_injective (congrArg (fun w : W => w.val) he))
    have card := Fintype.card_le_of_injective embed distinct
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := BitField),ZMod.card] at card
    exact card.trans (Nat.pow_le_pow_right (by decide) dim)
  · simp [Finset.not_nonempty_iff_eq_empty.mp occupied]

private def cosetEquiv (L : Space ι) (t : Vector ι) :
    L ≃ {x : Vector ι // coset L t x} where
  toFun x := ⟨x.val+t,by change x.val+t-t ∈ L; rw [add_sub_cancel_right]; exact x.property⟩
  invFun x := ⟨x.val-t,x.property⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val t)
  right_inv x := Subtype.ext (sub_add_cancel x.val t)

theorem coset_card (L : Space ι) (t : Vector ι) :
    (piece (coset L t)).card = 2 ^ finrank BitField L := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let eq : ↥(piece (coset L t)) ≃ L :=
    (Equiv.subtypeEquivRight (fun x => mem_piece _ x)).trans (cosetEquiv L t).symm
  have card := Fintype.card_congr eq
  rwa [Fintype.card_coe,Module.card_eq_pow_finrank (K := BitField),ZMod.card] at card

theorem cover_lower {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s) (t : Vector ι)
    {I : Type} [Fintype I] (P : I → Vector ι → Prop)
    (sound : ∀ i x, P i x → coset L t x) (cover : ∀ x, coset L t x → ∃ i, P i x)
    (closed : ∀ i, Stable (P i)) :
    2 ^ (finrank BitField L - s.card) ≤ Fintype.card I := by
  classical
  have sub : piece (coset L t) ⊆ Finset.univ.biUnion (fun i => piece (P i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x ((mem_piece _ _).mp hx)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(mem_piece _ _).mpr hi⟩
  have bound : (piece (coset L t)).card ≤ Fintype.card I * 2 ^ s.card :=
    (Finset.card_le_card sub).trans (by
      rw [← Finset.card_univ]
      apply Finset.card_biUnion_le_card_mul
      intro i _
      exact piece_card_le opt t _ (sound i) (closed i))
  have room := Submodule.finrank_mono (span_inside opt)
  rw [span_rank opt.blocks] at room
  rw [coset_card] at bound
  have split : finrank BitField L = (finrank BitField L - s.card) + s.card := by omega
  conv at bound => lhs; rw [split,pow_add]
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

theorem cover_attained {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s) (t : Vector ι) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Vector ι → Prop),
      Fintype.card I = 2 ^ (finrank BitField L - s.card) ∧
      (∀ x, coset L t x ↔ ∃ i, P i x) ∧ ∀ i, Stable (P i) := by
  classical
  let W := span s
  have inL : W ≤ L := span_inside opt
  let A := W.comap L.subtype
  obtain ⟨Q,compl⟩ := A.exists_isCompl
  let : Fintype Q := Fintype.ofFinite Q
  let P (q : Q) := coset W (t + q.val.val)
  refine ⟨Q,inferInstance,P,?_,?_,fun q => stable_coset (span_closed opt.blocks) _⟩
  · have both := Submodule.finrank_sup_add_finrank_inf_eq A Q
    rw [compl.sup_eq_top,compl.inf_eq_bot,finrank_top,finrank_bot,add_zero] at both
    have dim : finrank BitField A = s.card :=
      (Submodule.comapSubtypeEquivOfLe inL).finrank_eq.trans (span_rank opt.blocks)
    rw [dim] at both
    rw [Module.card_eq_pow_finrank (K := BitField),ZMod.card]
    congr 1
    omega
  · intro x
    constructor
    · intro hx
      obtain ⟨a,q,ha,hq,split⟩ := Submodule.codisjoint_iff_exists_add_eq.mp compl.codisjoint
        (⟨x-t,hx⟩ : L)
      have eq : a.val + q.val = x-t := congrArg (fun u : L => u.val) split
      have w : a.val ∈ W := ha
      have back : x - (t + q.val) = a.val := by
        rw [sub_add_eq_sub_sub,← eq,add_sub_cancel_right]
      exact ⟨⟨q,hq⟩,by change x - (t + q.val) ∈ W; rwa [back]⟩
    · rintro ⟨q,hit⟩
      change x - (t + q.val.val) ∈ W at hit
      have r : x-t = (x - (t+q.val.val)) + q.val.val := by abel
      change x-t ∈ L
      rw [r]
      exact L.add_mem (inL hit) q.val.property

end CanonicalResidual.AffineBinaryCover
