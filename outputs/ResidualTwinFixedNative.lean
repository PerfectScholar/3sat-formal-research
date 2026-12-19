import ResidualPairPlanner
import GridEliminationNative

/-! Distinct ternary supports make both of the new preprocessing tests inert. -/
namespace CanonicalResidual.Paired

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

private theorem encoded_scope_eq (c : Clause Nat) :
    Obligation.names c.toFinset = DistinctSupports.support c := by
  ext v
  constructor
  · intro m
    obtain ⟨s,hs⟩ := Obligation.mem_names.mp m
    exact DistinctSupports.support_mem.mpr ⟨(v,s),List.mem_toFinset.mp hs,rfl⟩
  · intro m
    obtain ⟨⟨w,s⟩,hs,hv⟩ := DistinctSupports.support_mem.mp m
    change w = v at hv
    subst w
    exact Obligation.mem_names.mpr ⟨s,List.mem_toFinset.mpr hs⟩

private theorem encode_from_clause {f : CNF Nat} {r : Row} (member : r ∈ encode f) :
    ∃ c ∈ f, c.toFinset = r := by
  obtain ⟨c,hc,hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp member).1
  exact ⟨c,List.mem_toFinset.mp hc,hr⟩

theorem distinct_unique {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) :
    ∀ c ∈ encode f, ∀ d ∈ encode f, Obligation.names c = Obligation.names d → c = d := by
  intro c hc d hd same
  obtain ⟨x,hx,rfl⟩ := encode_from_clause hc
  obtain ⟨y,hy,rfl⟩ := encode_from_clause hd
  rw [encoded_scope_eq,encoded_scope_eq] at same
  rw [shape.2 x hx y hy same]

theorem distinct_edges {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) :
    edges (encode f) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ listed
  have pos := (edge_spec.mp listed).2.2.1
  obtain ⟨r,hr,_,_⟩ := mem_vars.mp pos
  obtain ⟨c,hc,rfl⟩ := encode_from_clause hr
  have scope : Obligation.names c.toFinset ⊆ vars (encode f) := by
    intro v member
    obtain ⟨s,hs⟩ := Obligation.mem_names.mp member
    exact mem_vars.mpr ⟨_,hr,s,hs⟩
  have bound := Finset.card_le_card scope
  rw [encoded_scope_eq,(shape.1 c hc).2] at bound
  have bodies := edge_in_bodies (by omega) listed
  rw [Twin.bodies_empty_of_unique (distinct_unique shape)] at bodies
  exact Finset.notMem_empty _ bodies

def PairFixed (f : CNF Nat) : Prop :=
  (∀ c ∈ f, c.length ≤ 3) ∧ edges (encode f) = ∅ ∧ Twin.fold (encode f) = encode f

theorem distinct_pairFixed {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) :
    PairFixed f :=
  ⟨fun c hc => (shape.1 c hc).1.le,distinct_edges shape,
    Twin.fold_fixed_of_unique (GridBarrier.encoded_source_width f shape) (distinct_unique shape)⟩

theorem pairFixed_prepare {f : CNF Nat} (fixed : PairFixed f) (cap : Nat) :
    prepare cap (encode f) = encode f := by
  have absent : offer cap (encode f) = none := by
    simp [offer,plan,fixed.2.1]
  simpa [prepare,absent] using fixed.2.2

theorem pairFixed_npHard : NPHard encCNF {f | PairFixed f ∧ f.Satisfiable} := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,?_⟩
  intro f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  change f ∈ ThreeSAT ↔ PairFixed (SupportBlindReduction.reduceThreeSAT f) ∧
    (SupportBlindReduction.reduceThreeSAT f).Satisfiable
  rw [SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨distinct_pairFixed shape,yes.2⟩,fun yes => ⟨shape,yes.2⟩⟩

end CanonicalResidual.Paired

#print axioms CanonicalResidual.Paired.distinct_edges
#print axioms CanonicalResidual.Paired.pairFixed_prepare
#print axioms CanonicalResidual.Paired.pairFixed_npHard
