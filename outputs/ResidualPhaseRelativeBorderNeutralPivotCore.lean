import ResidualPhaseRelativeBorderNeutralPivotRun
import ResidualNAEBinaryBarrier

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot

open Cslib.Logic.PL Cslib.Complexity

def incident (edges : NAE.Hypergraph) (v : Nat) : NAE.Hypergraph :=
  edges.filter (v∈·)

theorem neutral_nae_iff {edges : NAE.Hypergraph} {v : Nat} :
    neutral (NAE.encode edges) v=true ↔
      ∀ e∈incident edges v, ∀ q∈incident edges v, ∃ w∈e, w∈q ∧ w≠v := by
  constructor
  · intro safe e he q hq
    obtain ⟨eIn,eAt⟩ := Finset.mem_filter.mp he
    obtain ⟨qIn,qAt⟩ := Finset.mem_filter.mp hq
    have positive : only v true (NAE.row e true)=true := only_iff.mpr (by simp [NAE.mem_row,eAt])
    have negative : only v false (NAE.row q false)=true := only_iff.mpr (by simp [NAE.mem_row,qAt])
    obtain ⟨⟨w,b⟩,used,off,other⟩ := clash_iff.mp (neutral_iff.mp safe _
      (NAE.mem_encode.mpr ⟨e,eIn,true,rfl⟩) positive _ (NAE.mem_encode.mpr ⟨q,qIn,false,rfl⟩) negative)
    exact ⟨w,(NAE.mem_row.mp used).1,(NAE.mem_row.mp (show (w,!b)∈NAE.row q false from other)).1,off⟩
  · intro condition
    apply neutral_iff.mpr
    intro r hr positive s hs negative
    obtain ⟨e,he,b,rfl⟩ := NAE.mem_encode.mp hr
    obtain ⟨q,hq,c,rfl⟩ := NAE.mem_encode.mp hs
    obtain ⟨eAt,signB⟩ := NAE.mem_row.mp (only_iff.mp positive).1
    obtain ⟨qAt,signC⟩ := NAE.mem_row.mp (only_iff.mp negative).1
    subst b c
    obtain ⟨w,hw,also,off⟩ :=
      condition e (Finset.mem_filter.mpr ⟨he,eAt⟩) q (Finset.mem_filter.mpr ⟨hq,qAt⟩)
    exact clash_iff.mpr ⟨(w,true),NAE.mem_row.mpr ⟨hw,rfl⟩,off,NAE.mem_row.mpr ⟨also,rfl⟩⟩

theorem neutral_nae_linear_iff {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (linear : NAE.LargeUnions edges 2) (v : Nat) :
    neutral (NAE.encode edges) v=true ↔ (incident edges v).card≤1 := by
  rw [neutral_nae_iff]
  constructor
  · intro condition
    apply Finset.card_le_one_iff.mpr
    intro e q he hq
    by_contra different
    obtain ⟨w,heW,hqW,off⟩ := condition e he q hq
    obtain ⟨eUsed,eAt⟩ := Finset.mem_filter.mp he
    obtain ⟨qUsed,qAt⟩ := Finset.mem_filter.mp hq
    have overlap := NAE.overlap_small uniform linear eUsed qUsed different
    have both : ({w,v} : Finset Nat) ⊆ e∩q := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | same
      · exact Finset.mem_inter.mpr ⟨heW,hqW⟩
      · have eq := Finset.mem_singleton.mp same
        simpa [eq] using (Finset.mem_inter.mpr ⟨eAt,qAt⟩ : v∈e∩q)
    have count := Finset.card_le_card both
    rw [Finset.card_insert_of_notMem (by simpa using off),Finset.card_singleton] at count
    omega
  · intro bounded e he q hq
    have equal := Finset.card_le_one_iff.mp bounded he hq
    subst q
    obtain ⟨old,_⟩ := Finset.mem_filter.mp he
    have larger : ({v} : Finset Nat).card<e.card := by simp [uniform e old]
    obtain ⟨w,hw,off⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
    exact ⟨w,hw,hw,by simpa using off⟩

private theorem active_nae_iff {edges : NAE.Hypergraph} {v : Nat} :
    v∈(NAE.encode edges).distinctVars ↔ ∃ e∈edges, v∈e := by
  constructor
  · intro hot
    obtain ⟨r,hr,s,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hot)
    obtain ⟨e,he,b,rfl⟩ := NAE.mem_encode.mp hr
    exact ⟨e,he,(NAE.mem_row.mp seen).1⟩
  · rintro ⟨e,he,hv⟩
    exact CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨_,NAE.mem_encode.mpr ⟨e,he,true,rfl⟩,true,NAE.mem_row.mpr ⟨hv,rfl⟩⟩)

theorem linear_nae_fixed_iff {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (linear : NAE.LargeUnions edges 2) :
    sweep (NAE.encode edges)=NAE.encode edges ↔
      ∀ e∈edges, ∀ v∈e, 2≤(incident edges v).card := by
  rw [sweep_fixed_iff]
  constructor
  · intro empty e he v hv
    by_contra small
    have good := (neutral_nae_linear_iff uniform linear v).mpr (by omega)
    have selected : v∈candidates (NAE.encode edges) :=
      List.mem_filter.mpr ⟨active_nae_iff.mpr ⟨e,he,hv⟩,good⟩
    rw [empty] at selected
    contradiction
  · intro hasTwo
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v selected
    obtain ⟨active,good⟩ := List.mem_filter.mp selected
    obtain ⟨e,he,hv⟩ := active_nae_iff.mp active
    have many := hasTwo e he v hv
    have few := (neutral_nae_linear_iff uniform linear v).mp good
    omega

theorem minimal_linear_core_fixed {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (linear : NAE.LargeUnions edges 2) (no : ¬ ∃ a, NAE.Coloring edges a)
    (minimal : ∀ e∈edges, ∃ a, NAE.Coloring (edges.erase e) a) :
    sweep (NAE.encode edges)=NAE.encode edges := by
  apply (linear_nae_fixed_iff uniform linear).mpr
  intro e he v hv
  have live : 1≤(incident edges v).card := Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hv⟩⟩
  have notOne := NAE.no_leaf_of_minimal_noncolorable edges uniform no minimal he hv
  change (incident edges v).card≠1 at notOne
  omega

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot
