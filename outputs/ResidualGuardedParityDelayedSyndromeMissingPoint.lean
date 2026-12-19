import ResidualGuardedParityDelayedSyndromeRigidity

/-! An injective signature of a cube with one excluded point has no nonzero period. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open Cslib.Logic.PL

def SeparatesScope (G : Equations) (f : Factor) : Prop :=
  ∀ a b : Assignment, (∀ q ∈ G.zipIdx, value f.1 q.1 a = value f.1 q.1 b) →
    ∀ v ∈ f.1, a v = b v

theorem value_shift (ns : List Nat) (e : Eqn) (a b : Assignment) :
    value ns e (Quotient.shift a b) = value ns e a + value ns e b :=
  Quotient.linear_shift (restrict ns e) a b

theorem value_of_agreement (ns : List Nat) (e : Eqn) {a b : Assignment}
    (agrees : ∀ v ∈ ns, a v = b v) : value ns e a = value ns e b := by
  unfold value
  rw [List.map_congr_left (show ∀ v ∈ restrict ns e, a v = b v from fun v hv =>
    agrees v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))]

theorem rigid_of_missing_point (G : Equations) (f : Factor) (excluded : Assignment)
    (separates : SeparatesScope G f) (live : ∃ a, Local f a)
    (local_exact : ∀ a, Local f a ↔ ∃ v ∈ f.1, a v ≠ excluded v) : Rigid G f := by
  intro s moves q hq
  by_contra nonzero
  obtain ⟨a,localA⟩ := live
  obtain ⟨b,_,translation⟩ := moves a localA
  let delta := Quotient.shift a b
  have signature (r : Eqn × Nat) (hr : r ∈ G.zipIdx) : value f.1 r.1 delta = s r.2 := by
    rw [show delta = Quotient.shift a b from rfl,value_shift,translation _ hr]
    cases value f.1 r.1 a <;> cases s r.2 <;> decide
  let previous := Quotient.shift excluded delta
  have previousSig (r : Eqn × Nat) (hr : r ∈ G.zipIdx) :
      value f.1 r.1 previous = value f.1 r.1 excluded + s r.2 := by
    rw [show previous = Quotient.shift excluded delta from rfl, value_shift, signature _ hr]
  have previousModel : Local f previous := by
    apply (local_exact _).mpr
    by_contra missed
    have identical : ∀ v ∈ f.1, previous v = excluded v := by
      intro v hv
      by_contra different
      exact missed ⟨v,hv,different⟩
    have vanished := (previousSig q hq).symm.trans (value_of_agreement _ _ identical)
    cases probe : value f.1 q.1 excluded <;> cases tail : s q.2 <;> simp_all
  obtain ⟨bad,badModel,ends⟩ := moves previous previousModel
  have same : ∀ r ∈ G.zipIdx, value f.1 r.1 bad = value f.1 r.1 excluded := by
    intro r hr
    rw [ends _ hr,previousSig _ hr]
    cases value f.1 r.1 excluded <;> cases s r.2 <;> decide
  obtain ⟨v,used,different⟩ := (local_exact _).mp badModel
  exact different (separates _ _ same v used)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.rigid_of_missing_point
