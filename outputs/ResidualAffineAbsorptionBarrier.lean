import ResidualAffineAbsorption
import SupportBlindNative

/-! The fixed points of affine absorption still include a polynomial image of all of 3-SAT. -/
namespace CanonicalResidual.AffineAbsorption

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (DistinctThree support)
open PhaseJoin.Neighbourhood

private theorem row_distinct {x y z : Nat} {p q s : Bool}
    (size : (support [(x,p),(y,q),(z,s)]).card = 3) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rw [DistinctSupports.support_triple] at size
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · subst y
    have small : ({x,z} : Finset Nat).card ≤ 2 := DistinctSupports.card_pair x z
    simp at size
    omega
  · subst z
    have eq : ({x,y,x} : Finset Nat) = {x,y} := by ext; simp [or_comm]
    rw [eq] at size
    have small := DistinctSupports.card_pair x y
    omega
  · subst z
    have small := DistinctSupports.card_pair y x
    simp at size
    have eq : ({x,y} : Finset Nat) = {y,x} := by ext; simp [or_comm]
    rw [eq] at size
    omega

private theorem ternary_eligible_false {f : CNF Nat} (shape : DistinctThree f)
    {x y z : Nat} {p q s : Bool} (hr : [(x,p),(y,q),(z,s)] ∈ f) :
    AffineCertificate.eligible f [(x,p),(y,q),(z,s)] = false := by
  apply Bool.eq_false_iff.mpr
  intro active
  let other : Clause Nat := [(x,!p),(y,!q),(z,s)]
  have available : other ∈ AffineCertificate.rows (AffineCertificate.gateAt [(x,p),(y,q),(z,s)]) := by
    cases p <;> cases q <;> cases s <;>
      simp [other,AffineCertificate.rows,AffineCertificate.gateAt,Bool.xor]
  have covered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp active).2 other available
  obtain ⟨d,hd,test⟩ := List.any_eq_true.mp covered
  have sub : d ⊆ other := fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp test l hl)
  have eqSupp : support other = support [(x,p),(y,q),(z,s)] := by
    simp only [other,DistinctSupports.support_triple]
  have same : d = [(x,p),(y,q),(z,s)] := by
    apply shape.2 d hd _ hr
    refine Finset.eq_of_subset_of_card_le (eqSupp ▸ DistinctSupports.support_mono sub) ?_
    rw [(shape.1 d hd).2,(shape.1 _ hr).2]
  have hx := sub (same ▸ (List.mem_cons_self : (x,p) ∈ [(x,p),(y,q),(z,s)]))
  obtain ⟨xy,xz,_⟩ := row_distinct (shape.1 _ hr).2
  cases p <;> simp [other,xy,xz] at hx

theorem reduce_fixed_distinct_support {f : CNF Nat} (shape : DistinctThree f) :
    reduce (f,[]) = ([],f) := by
  have equations : MixedAffine.equations f = [] := by
    unfold MixedAffine.equations AffineCertificate.extract
    have none : f.filter (AffineCertificate.eligible f) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      have width := (shape.1 r hr).1
      rcases r with _ | ⟨⟨x,p⟩,_ | ⟨⟨y,q⟩,_ | ⟨⟨z,s⟩,tail⟩⟩⟩ <;> simp at width
      subst tail
      exact Bool.eq_false_iff.mp (ternary_eligible_false shape hr)
    have units : f.filter MixedAffine.isUnit = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      simp [MixedAffine.isUnit,(shape.1 r hr).1]
    simp [none,units]
  have ordinary : retain ([],f) = f := by
    apply List.filter_eq_self.mpr
    intro r hr
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro entailed
    have width := (shape.1 r hr).1
    rcases r with _ | ⟨⟨x,p⟩,_ | ⟨⟨y,q⟩,_ | ⟨⟨z,s⟩,tail⟩⟩⟩ <;> simp at width
    subst tail
    obtain ⟨xy,xz,yz⟩ := row_distinct (shape.1 _ hr).2
    let a (v : Nat) := if v = x then !p else if v = y then !q else !s
    have model : (AffineSystem.Holds ([] : XORSAT.System) a) := by simp [AffineSystem.Holds]
    have value := (affineImplies_exact ..).mp entailed a model
    cases p <;> cases q <;> cases s <;>
      simp [a,Literal.eval,Clause.eval_cons,Ne.symm xy,Ne.symm xz,Ne.symm yz] at value
  unfold reduce prepare project
  rw [equations]
  change (PhaseJoin.AffineRows.project [] (hidden (([],retain ([],f)),[])),retain ([],f)) = ([],f)
  rw [ordinary]
  rfl

def FixedSAT : Set (CNF Nat) := { f | reduce (f,[]) = ([],f) ∧ f ∈ ThreeSAT }

theorem fixed_sat_npHard : NPHard encCNF FixedSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape : DistinctThree g := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ r ∈ g, r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  rw [SupportBlindReduction.reduceThreeSAT_correct]
  change (DistinctThree g ∧ g.Satisfiable) ↔ reduce (g,[]) = ([],g) ∧ (∀ r ∈ g, r.length ≤ 3) ∧ g.Satisfiable
  exact ⟨fun h => ⟨reduce_fixed_distinct_support shape,width,h.2⟩,fun h => ⟨shape,h.2.2⟩⟩

end CanonicalResidual.AffineAbsorption
