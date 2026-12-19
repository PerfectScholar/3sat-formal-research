import ResidualSemanticSupportSplitDerivation
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Finset
open scoped symmDiff

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def cutFact (ends : E → Sym2 V) (charge : V → Bool) (s : Finset V) : Fact (SplitName E) :=
  parityFact ((Multigraph.edgeCut ends s).map inlEmbedding) (parityOn s charge)

omit [DecidableEq E] in
theorem cutFact_holds (ends : E → Sym2 V) (charge : V → Bool) (s : Finset V) (a : SplitName E → Bool) :
    (cutFact ends charge s).holds a ↔ parityOn (Multigraph.edgeCut ends s) (a ∘ Sum.inl)=parityOn s charge := by
  change parityOn ((Multigraph.edgeCut ends s).map inlEmbedding) a=parityOn s charge ↔ _
  rw [parityOn_inl]

theorem cut_parity_union (ends : E → Sym2 V) (a : E → Bool) {s t : Finset V} (disjoint : Disjoint s t) :
    parityOn (Multigraph.edgeCut ends (s∪t)) a =
      (parityOn (Multigraph.edgeCut ends s) a ^^ parityOn (Multigraph.edgeCut ends t) a) := by
  rw [← Finset.symmDiff_eq_union disjoint,Multigraph.edgeCut_symmDiff,parityOn_symmDiff]

theorem cut_parity_incidence (ends : E → Sym2 V) (s : Finset V) (a : E → Bool) :
    parityOn (Multigraph.edgeCut ends s) a=parityOn s (fun v => parityOn (Multigraph.incidence ends v) a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v t absent ih =>
    have disjoint : Disjoint {v} t := disjoint_singleton_left.mpr absent
    rw [← Finset.singleton_union,cut_parity_union ends a disjoint,Multigraph.edgeCut_singleton,ih,
      parityOn_union disjoint,parityOn_singleton]

theorem cut_card_bound {ends : E → Sym2 V} {degree : Nat}
    (degreeBound : ∀ v, (Multigraph.incidence ends v).card ≤ degree) (s : Finset V) :
    (Multigraph.edgeCut ends s).card ≤ s.card*degree := by
  have subset : Multigraph.edgeCut ends s ⊆ s.biUnion (Multigraph.incidence ends) := by
    intro e he
    obtain ⟨u,hu,v,hv,edge⟩ := Multigraph.mem_edgeCut.mp he
    have ne : u≠v := fun h => mem_compl.mp hv (h ▸ hu)
    exact mem_biUnion.mpr ⟨u,hu,Multigraph.mem_incidence_of_ends_eq edge |>.mpr ⟨Or.inl rfl,ne⟩⟩
  exact (card_le_card subset).trans (card_biUnion_le_card_mul _ _ _ (fun v _ => degreeBound v))

theorem derive_vertex_cut {ends : E → Sym2 V} {charge : V → Bool} {k w : Nat}
    (two : 2 ≤ k) (three : 3 ≤ w) (v : V) (fits : (Multigraph.edgeCut ends {v}).card ≤ w) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w (cutFact ends charge {v}) := by
  rw [Multigraph.edgeCut_singleton] at fits
  unfold cutFact
  rw [Multigraph.edgeCut_singleton,parityOn_singleton]
  exact derive_parity two three _ fits (charge v) (fun _ hr => CNF.mem_tseitinFormula.mpr ⟨v,hr⟩)

theorem derive_cut {ends : E → Sym2 V} {charge : V → Bool} {k w : Nat}
    (two : 2 ≤ k) (three : 3 ≤ w) (s : Finset V)
    (fits : ∀ t⊆s, (Multigraph.edgeCut ends t).card ≤ w) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w (cutFact ends charge s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine .infer [] (Nat.zero_le _) ?_ (by simp) ?_
    · simp [cutFact,parityFact]
    · intro a _
      simp [cutFact,parityFact]
  | @insert v s absent ih =>
    let single := cutFact ends charge {v}
    let others := cutFact ends charge s
    have width : (cutFact ends charge (insert v s)).scope.card ≤ w := by
      simpa only [cutFact,parityFact,Finset.card_map] using fits (insert v s) subset_rfl
    have first : Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w single :=
      derive_vertex_cut two three v (fits {v} (singleton_subset_iff.mpr (mem_insert_self ..)))
    have rest : Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w others :=
      ih (fun u hu => fits u (hu.trans (subset_insert ..)))
    refine .infer [single,others] two width ?_ ?_
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact first
      · exact rest
    · intro a models
      have left := (cutFact_holds ends charge {v} a).mp (models single (by simp))
      have right := (cutFact_holds ends charge s a).mp (models others (by simp))
      have apart : Disjoint {v} s := disjoint_singleton_left.mpr absent
      apply (cutFact_holds ends charge (insert v s) a).mpr
      rw [← Finset.singleton_union,cut_parity_union ends _ apart,parityOn_union apart,left,right]

theorem derive_partition {I : Type*} [Fintype I] [DecidableEq I]
    {ends : E → Sym2 V} {charge : V → Bool} {k w : Nat} (two : 2 ≤ k) (three : 3 ≤ w)
    (group : I → Finset V) (cover : (univ : Finset I).biUnion group=univ)
    (apart : ((univ : Finset I) : Set I).PairwiseDisjoint group)
    (count : Fintype.card I ≤ k) (fits : ∀ i, ∀ t⊆group i, (Multigraph.edgeCut ends t).card ≤ w) :
    Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) k w (parityFact ∅ (parityOn univ charge)) := by
  let premises := (univ : Finset I).toList.map (fun i => cutFact ends charge (group i))
  have length : premises.length ≤ k := by simpa [premises] using count
  refine .infer premises length (by simp [parityFact]) ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact derive_cut two three (group i) (fits i)
  · intro a models
    have equal (i : I) :
        parityOn (group i) (fun v => parityOn (Multigraph.incidence ends v) (a ∘ Sum.inl)) =
          parityOn (group i) charge := by
      rw [← cut_parity_incidence]
      exact (cutFact_holds ends charge _ a).mp (models _ (List.mem_map_of_mem (by simp)))
    have all :
        parityOn univ (fun v => parityOn (Multigraph.incidence ends v) (a ∘ Sum.inl))=parityOn univ charge := by
      rw [← cover,parityOn_biUnion apart,parityOn_biUnion apart]
      exact parityOn_congr (fun i _ => equal i)
    simpa only [parityFact,parityOn_empty,Tseitin.parityOn_univ_parityOn_incidence_eq_false] using all

end CanonicalResidual.SemanticSupport
