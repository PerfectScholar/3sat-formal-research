import ResidualSemanticSupportCutBatches
import ResidualSemanticSupportExpander

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Finset

section Buckets

variable {V : Type*} [Fintype V] [DecidableEq V] {n k b : Nat}

def bucket (index : V → Fin n) (b : Nat) (i : Fin k) : Finset V :=
  univ.filter (fun v => (index v).val/b=i.val)

theorem bucket_cover (index : V → Fin n) (positive : 0<b) (enough : n≤k*b) :
    (univ : Finset (Fin k)).biUnion (bucket index b)=univ := by
  ext v
  simp only [mem_biUnion,mem_univ,true_and,iff_true]
  have j : (index v).val/b<k :=
    (Nat.div_lt_iff_lt_mul positive).mpr ((index v).isLt.trans_le enough)
  exact ⟨⟨_,j⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [DecidableEq V] in
theorem bucket_disjoint (index : V → Fin n) (b : Nat) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (bucket index b) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hi hj
  exact ne (Fin.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

omit [DecidableEq V] in
theorem bucket_card (index : V ↪ Fin n) (positive : 0<b) (i : Fin k) :
    (bucket index b i).card≤b := by
  have fits : (bucket index b i).card≤(range b).card := by
    apply card_le_card_of_injOn (fun v => (index v).val%b)
    · intro v _
      exact mem_range.mpr (Nat.mod_lt _ positive)
    · intro u hu v hv eq
      change (index u).val%b=(index v).val%b at eq
      have bu : (index u).val/b=i.val := (mem_filter.mp hu).2
      have bv : (index v).val/b=i.val := (mem_filter.mp hv).2
      apply index.injective
      apply Fin.ext
      calc
        (index u).val = (index u).val%b+b*((index u).val/b) := (Nat.mod_add_div ..).symm
        _ = (index v).val%b+b*((index v).val/b) := by rw [eq,bu,bv]
        _ = (index v).val := Nat.mod_add_div ..
  simpa only [card_range] using fits

end Buckets

section Upper

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem batch_upper {ends : E → Sym2 V} {charge : V → Bool} {k b degree w : Nat}
    (two : 2≤k) (positive : 0<b) (enough : Fintype.card V≤k*b)
    (three : 3≤w) (room : b*degree≤w)
    (degreeBound : ∀ v, (Multigraph.incidence ends v).card≤degree) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w (parityFact ∅ (parityOn univ charge)) := by
  classical
  let e := (Fintype.equivFin V).toEmbedding
  apply derive_partition two three (bucket e b) (bucket_cover e positive enough) (bucket_disjoint e b)
    (by simp)
  intro i t inside
  have size : t.card≤b := (card_le_card inside).trans (bucket_card e positive i)
  exact (cut_card_bound degreeBound t).trans ((Nat.mul_le_mul_right degree size).trans room)

theorem ceiling_batch {n k : Nat} (nonempty : 0<n) (positive : 0<k) :
    n≤k*((n-1)/k+1) := by
  have parts := Nat.mod_add_div (n-1) k
  have remainder := Nat.mod_lt (n-1) positive
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem ceiling_batch_minimal {n k b : Nat} (nonempty : 0<n) (positive : 0<k)
    (covers : n≤k*b) : (n-1)/k+1≤b := by
  apply Nat.succ_le_of_lt
  exact (Nat.div_lt_iff_lt_mul positive).mpr (by
    rw [Nat.mul_comm b]
    omega)

theorem ceiling_batch_le_extra (n k : Nat) : (n-1)/k+1≤n/k+1 :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le ..))

def offeredWidth (n k degree : Nat) : Nat := max 3 (((n-1)/k+1)*degree)

theorem offered_width_one_vertex_per_batch {n : Nat} (positive : 0<n) (degree : Nat) :
    offeredWidth n n degree=max 3 degree := by
  have last : n-1<n := by omega
  simp [offeredWidth,Nat.div_eq_of_lt last]

theorem batch_upper_at_ceiling {ends : E → Sym2 V} {charge : V → Bool} {k degree : Nat}
    (two : 2≤k) (nonempty : 0<Fintype.card V)
    (degreeBound : ∀ v, (Multigraph.incidence ends v).card≤degree) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF)
      k (offeredWidth (Fintype.card V) k degree) (parityFact ∅ (parityOn univ charge)) :=
  batch_upper two (Nat.succ_pos _) (ceiling_batch nonempty (by omega)) (le_max_left ..) (le_max_right ..) degreeBound

theorem offered_product_bound {n k degree : Nat} (limit : k≤n) (d : 3≤degree) :
    k*offeredWidth n k degree≤2*degree*n := by
  have atLeast : 3≤((n-1)/k+1)*degree := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [offeredWidth,max_eq_right atLeast]
  calc
    k*(((n-1)/k+1)*degree) ≤ k*((n/k+1)*degree) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul_right degree (ceiling_batch_le_extra n k))
    _ = (k*(n/k)+k)*degree := by rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    _ ≤ (n+n)*degree := Nat.mul_le_mul_right degree
      (Nat.add_le_add (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n k) limit)
    _ = 2*degree*n := by ring

theorem split_budget_pair {ends : E → Sym2 V} {charge : V → Bool} {scale degree k : Nat}
    (connected : (Multigraph.toSimpleGraph ends).Connected)
    (expand : ScaledExpansion (Multigraph.edgeCut ends) scale)
    (two : 2≤k) (nonempty : 0<Fintype.card V)
    (positive : 1≤degree) (degreeBound : ∀ v, (Multigraph.incidence ends v).card≤degree)
    (odd : parityOn univ charge=true) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF)
      k (offeredWidth (Fintype.card V) k degree) (parityFact ∅ true) ∧
    (∀ w (out : Fact (SplitName E)), Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w out →
      (∀ a, ¬out.holds a) → Fintype.card V≤(k+1)*max 1 (scale*(w*degree))) := by
  constructor
  · simpa only [odd] using batch_upper_at_ceiling (ends := ends) (charge := charge) two nonempty degreeBound
  · intro w out proof rejects
    exact split_budget connected expand positive degreeBound proof rejects

end Upper

end CanonicalResidual.SemanticSupport
