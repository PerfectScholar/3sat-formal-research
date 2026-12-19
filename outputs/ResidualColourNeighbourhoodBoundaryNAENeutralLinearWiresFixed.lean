import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresAssembly

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow neg)

set_option maxRecDepth 18500
set_option maxHeartbeats 2500000

theorem linear_no_edges {f : Formula} (shape : f.IsExactThreeDistinct) (linear : LinearRows f) :
    Quotient.edges f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨t,fromFilter,_⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨fromRows,checks⟩ := List.mem_filter.mp fromFilter
  obtain ⟨r,src,placed⟩ := List.mem_flatMap.mp fromRows
  have old := Quotient.view_perm placed
  have apart := bne_iff_ne.mp (Bool.and_eq_true_iff.mp checks).1
  obtain ⟨s,mate,matching⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp checks).2
  have chosen : sameRow s (Quotient.mateRow t) = true ∨ sameRow s ((Quotient.mateRow t).map neg) = true := by
    simpa using matching
  have accept {q : Row} (match' : sameRow s q = true) {l : Lit} (has : l ∈ q) : l ∈ s :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp match').1 l has)
  have witness : t.1.1 ∈ s.map Prod.fst ∧ t.2.1.1 ∈ s.map Prod.fst ∧
      ∃ l ∈ Quotient.baseRow t, neg l ∈ s := by
    rcases chosen with plain | complemented
    · have u : t.1 ∈ s := accept plain (by simp [Quotient.mateRow])
      have v : t.2.1 ∈ s := accept plain (by simp [Quotient.mateRow])
      exact ⟨List.mem_map_of_mem u,List.mem_map_of_mem v,
        t.2.2,by simp [Quotient.baseRow],accept plain (by simp [Quotient.mateRow])⟩
    · have u : neg t.1 ∈ s := accept complemented (List.mem_map_of_mem (by simp [Quotient.mateRow]))
      have v : neg t.2.1 ∈ s := accept complemented (List.mem_map_of_mem (by simp [Quotient.mateRow]))
      exact ⟨List.mem_map.mpr ⟨neg t.1,u,rfl⟩,List.mem_map.mpr ⟨neg t.2.1,v,rfl⟩,
        t.1,by simp [Quotient.baseRow],u⟩
  obtain ⟨inS,alsoS,l,listed,opposed⟩ := witness
  have inR : t.1 ∈ r := old.mem_iff.mp (by simp [Quotient.baseRow])
  have alsoR : t.2.1 ∈ r := old.mem_iff.mp (by simp [Quotient.baseRow])
  have eq := linear r src s mate _ (List.mem_map_of_mem inR) _ (List.mem_map_of_mem alsoR) apart inS alsoS
  have flipped : neg l ∈ r := eq.symm ▸ opposed
  have signs := List.inj_on_of_nodup_map (shape r src).2 (old.mem_iff.mp listed) flipped rfl
  have impossible := congrArg Prod.snd signs
  cases bit : l.2 <;> simp [neg,bit] at impossible

theorem wired_quotient_fixed {f : Formula} (shape : f.IsExactThreeDistinct) (linear : LinearRows f) :
    Quotient.Closure.close (wired f) = wired f :=
  (Quotient.Closure.close_fixed_iff (wired_exact shape)).mpr (linear_no_edges (wired_exact shape) (wired_linear linear))

def sharedNames (r q : Row) : List Nat := ((r.map Prod.fst).filter (q.map Prod.fst).contains).dedup

theorem mem_shared_names {r q : Row} {x : Nat} : x ∈ sharedNames r q ↔ x ∈ r.map Prod.fst ∧ x ∈ q.map Prod.fst := by
  simp [sharedNames]

def rowCompatible (r q : Row) : Bool := (r == q) || decide ((sharedNames r q).length ≤ 1)

def linearCheck (f : Formula) : Bool := f.all (fun r => f.all (rowCompatible r))

theorem linear_check_exact (f : Formula) : linearCheck f = true ↔ LinearRows f := by
  simp only [linearCheck,List.all_eq_true,rowCompatible,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro checks r rIn q qIn u ur v vr apart uq vq
    rcases checks r rIn q qIn with same | bound
    · exact same
    · have sub : [u,v] ⊆ sharedNames r q := by
        intro w used
        rcases (by simpa using used : w = u ∨ w = v) with rfl | rfl
        · exact mem_shared_names.mpr ⟨ur,uq⟩
        · exact mem_shared_names.mpr ⟨vr,vq⟩
      have pair : [u,v].Nodup := by simp [apart]
      have lower := pair.length_le_of_subset sub
      exact (by simp at lower; omega : False).elim
  · intro linear r rIn q qIn
    by_cases same : r = q
    · exact .inl same
    · refine .inr ?_
      generalize eq : sharedNames r q = names
      rcases names with _ | ⟨u,_ | ⟨v,ns⟩⟩
      · decide
      · exact Nat.le_refl 1
      · have distinct : (u :: v :: ns).Nodup := eq ▸ List.nodup_dedup _
        have apart : u ≠ v := fun same => (List.nodup_cons.mp distinct).1 (by simp [same])
        have first : u ∈ sharedNames r q := eq.symm ▸ List.mem_cons_self
        have second : v ∈ sharedNames r q := eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have ⟨ur,uq⟩ := mem_shared_names.mp first
        have ⟨vr,vq⟩ := mem_shared_names.mp second
        exact (same (linear r rIn q qIn u ur v vr apart uq vq)).elim

#print axioms linear_no_edges
#print axioms wired_quotient_fixed
#print axioms linear_check_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
