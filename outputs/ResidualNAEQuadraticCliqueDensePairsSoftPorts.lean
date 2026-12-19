import ResidualNAEQuadraticCliqueDensePairsSoftShape

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover

set_option maxHeartbeats 2400000

def SignedSupportEq (as bs : List Coupling) : Prop :=
  ∀ {x y : Nat}, x ≠ y →
    (TwoClasses.lookupWeight as x y ≠ 0 ↔ TwoClasses.lookupWeight bs x y ≠ 0) ∧
      (0 < TwoClasses.lookupWeight as x y ↔ 0 < TwoClasses.lookupWeight bs x y)

theorem SignedSupportEq.symm {as bs : List Coupling} (eq : SignedSupportEq as bs) :
    SignedSupportEq bs as := by
  intro x y off
  exact ⟨(eq off).1.symm,(eq off).2.symm⟩

private theorem row_weight {xs : List Coupling} (clean : Fixed.Canonical xs)
    {r : Coupling} (seen : r ∈ xs) :
    TwoClasses.lookupWeight xs r.1.1 r.1.2 = r.2 := by
  have key : edge r.1.1 r.1.2 = r.1 := by simp [edge,(clean.2 r seen).1.le]
  have hit := Recover.find_key (key := Prod.fst) clean.1 seen
  simp [TwoClasses.lookupWeight,key,hit]

private theorem signed_row {as bs : List Coupling} (clean : Fixed.Canonical as)
    (same : SignedSupportEq as bs) {r : Coupling} (seen : r ∈ as) :
    ∃ s ∈ bs, s.1 = r.1 ∧ Budget.preferred s = Budget.preferred r := by
  have ⟨order,nonzero⟩ := clean.2 r seen
  have ⟨present,sign⟩ := same order.ne
  let w := TwoClasses.lookupWeight bs r.1.1 r.1.2
  have h : w ≠ 0 := present.mp (by rwa [row_weight clean seen])
  have key : edge r.1.1 r.1.2 = r.1 := by simp [edge,order.le]
  refine ⟨(r.1,w),?_,rfl,?_⟩
  · simpa only [key] using lookup_present h
  · unfold Budget.preferred
    change decide (0 < w) = decide (0 < r.2)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [row_weight clean seen] at sign
    exact sign.symm

private theorem signed_live {as bs : List Coupling} (clean : Fixed.Canonical as)
    (same : SignedSupportEq as bs) {v : Nat} (live : v ∈ liveNames as) :
    v ∈ liveNames bs := by
  obtain ⟨r,seen,endpt⟩ := Iteration.live_hit.mp live
  obtain ⟨s,found,key,_⟩ := signed_row clean same seen
  exact Iteration.live_hit.mpr ⟨s,found,by simpa only [key] using endpt⟩

theorem PortObstruction.of_signed_support {as bs : List Coupling} (shape : PortObstruction as)
    (clean : Fixed.Canonical bs) (same : SignedSupportEq as bs) : PortObstruction bs := by
  refine ⟨clean,?_,?_⟩
  · intro u v hu hv off
    obtain ⟨w,used⟩ := shape.complete (signed_live clean same.symm hu) (signed_live clean same.symm hv) off
    obtain ⟨s,seen,key,_⟩ := signed_row shape.canonical same used
    exact ⟨s.2,(Prod.ext key rfl : s = (edge u v,s.2)) ▸ seen⟩
  · intro ports width negative
    apply Bool.eq_false_of_not_eq_true
    intro hit
    obtain ⟨g,signs⟩ := (Gauge.switchable_exact _ _).mp hit
    have source : Gauge.Switches negative (PortPartition.outside ports as) g := by
      intro r hr
      obtain ⟨seen,outside⟩ := List.mem_filter.mp hr
      obtain ⟨s,found,key,sign⟩ := signed_row shape.canonical same seen
      have hs : s ∈ PortPartition.outside ports bs :=
        List.mem_filter.mpr ⟨found,by simpa only [key] using outside⟩
      simpa only [key,Gauge.demand,sign] using signs s hs
    have impossible := (Gauge.switchable_exact _ _).mpr ⟨g,source⟩
    rw [shape.unswitchable ports width negative] at impossible
    cases impossible

namespace SoftLock

theorem port_obstruction (e : Energy) : PortObstruction (pad e).2 :=
  (pad_port_obstruction e).of_signed_support (Fixed.normalize_canonical _) (SignedSupportEq.symm (sign_support e))

theorem joint_rewrite_refuses (e : Energy) (clauses : Nat) : Cubic.Closure.next clauses (pad e) = none :=
  (port_obstruction e).joint_rewrite_refuses (cubic_refuses e) clauses

#print axioms PortObstruction.of_signed_support
#print axioms port_obstruction
#print axioms joint_rewrite_refuses

end SoftLock
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
