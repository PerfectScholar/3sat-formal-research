import ResidualColourPaletteBoundaryGateWitnessSaturation

/-! Disjoint genuine triples cannot seed the width-three saturation if
their conflicting witness pairs necessarily cross between rows. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.Barrier

open Cslib.Logic.PL
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 5800
set_option maxHeartbeats 900000

private theorem cut_two {r : Clause Nat} {l : Lit}
    (short : r.length = 3) (nodup : r.Nodup) (used : l ∈ r) :
    (removeLiteral (r,l)).length = 2 := by
  rw [removeLiteral,← nodup.erase_eq_filter,List.length_erase_of_mem used,short]

theorem disjoint_resolvent_length {u v : Clause Nat} {l m : Lit}
    (uThree : u.length = 3) (vThree : v.length = 3) (uUnique : u.Nodup) (vUnique : v.Nodup)
    (ul : l ∈ u) (vm : m ∈ v) (disjoint : u.Disjoint v) :
    (resolvent ((u,v),l,m)).length = 4 := by
  have left : (removeLiteral (u,l)).Sublist u := List.filter_sublist
  have right : (removeLiteral (v,m)).Sublist v := List.filter_sublist
  have unique : (removeLiteral (u,l) ++ removeLiteral (v,m)).Nodup := by
    refine List.nodup_append.mpr ⟨uUnique.sublist left,vUnique.sublist right,?_⟩
    intro p hp q hq same
    subst q
    exact List.disjoint_left.mp disjoint (left.subset hp) (right.subset hq)
  rw [resolvent,List.dedup_eq_self.mpr unique,List.length_append,cut_two uThree uUnique ul,
    cut_two vThree vUnique vm]

theorem disjoint_triples_no_learning (q : Query)
    (triples : ∀ r ∈ q.2,r.length = 3 ∧ r.Nodup)
    (separate : ∀ u ∈ q.2, ∀ v ∈ q.2,u ≠ v → u.Disjoint v)
    (inside : ∀ r ∈ q.2, ∀ l ∈ r, ∀ m ∈ r, conflict (q.1,l,m) = false) :
    learn q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r learned
  obtain ⟨u,hu,v,hv,l,hl,m,hm,hit,width,rfl⟩ := learn_iff.mp learned
  have apart : u ≠ v := by
    intro same
    subst v
    exact Bool.false_ne_true ((inside u hu l hl m hm).symm.trans hit)
  obtain ⟨uThree,uUnique⟩ := triples u hu
  obtain ⟨vThree,vUnique⟩ := triples v hv
  have four := disjoint_resolvent_length uThree vThree uUnique vUnique hl hm (separate u hu v hv apart)
  omega

theorem already_closed {q : Query} (fixed : learn q ⊆ q.2) : closedCatalog q = q.2 := by
  have initial : Fixed q [] := by simpa only [Fixed,List.append_nil] using fixed
  have same : step q [] = [] := (step_fixed_iff q []).mpr initial
  simp only [closedCatalog,close,(tick_rounds q _).1,Function.iterate_fixed same,List.append_nil]

theorem disjoint_triples_fixed (q : Query)
    (triples : ∀ r ∈ q.2,r.length = 3 ∧ r.Nodup)
    (separate : ∀ u ∈ q.2, ∀ v ∈ q.2,u ≠ v → u.Disjoint v)
    (inside : ∀ r ∈ q.2, ∀ l ∈ r, ∀ m ∈ r, conflict (q.1,l,m) = false) :
    closedCatalog q = q.2 := by
  apply already_closed
  rw [disjoint_triples_no_learning q triples separate inside]
  exact List.nil_subset _

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.Barrier