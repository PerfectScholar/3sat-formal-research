import ResidualAffineCoverAliasContactLearning

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector (triples triples_length)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck shapeCheck_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

private theorem deck_width {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    {r : Names} (present : r ∈ deck f) : r.length ≤ 3 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp present
  simpa using width q hq

private theorem templates_bound {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    (templates f).length ≤ f.length * 27 := by
  unfold templates
  have step (r : Names) (hr : r ∈ deck f) : (triples r).length ≤ 27 := by
    rw [triples_length]
    exact Nat.pow_le_pow_left (deck_width width hr) 3
  simpa [deck] using List.length_flatMap_le step

private theorem pairs_bound (r : Names) : (pairs r).length ≤ r.length * r.length := by
  unfold pairs
  exact List.length_flatMap_le (fun _ _ => by simp)

private theorem shared_pairs_bound {f : CNF Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) : (sharedPairs f).length ≤ f.length * 9 := by
  unfold sharedPairs
  have step (r : Names) (hr : r ∈ deck f) : (pairs r).length ≤ 9 := by
    have cap := deck_width width hr
    exact (pairs_bound r).trans (Nat.mul_le_mul cap cap)
  simpa [deck] using List.length_flatMap_le step

theorem sharedMenu_bound {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    (sharedMenu f).length ≤ (f.length * 9) * (f.distinctVars.length * 3) := by
  have step (p : Pair) (_ : p ∈ sharedPairs f) :
      (pairOffers (f.distinctVars,p)).length ≤ f.distinctVars.length * 3 := by
    unfold pairOffers
    exact List.length_flatMap_le (fun _ _ => Nat.le_refl 3)
  unfold sharedMenu
  exact (List.length_flatMap_le step).trans (Nat.mul_le_mul_right _ (shared_pairs_bound width))

private theorem join_bound (p : Nat) (xs ys : Names) :
    (join (p,xs,ys)).length ≤ xs.length * (ys.length * 3) := by
  unfold join
  exact List.length_flatMap_le (fun _ _ => List.length_flatMap_le (fun _ _ => Nat.le_refl 3))

theorem pathMenu_bound {f : CNF Nat} {d : Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (degree : ∀ v ∈ f.distinctVars, (neighbors (deck f,v)).dedup.length ≤ d) :
    (pathMenu f).length ≤ (f.length * 27) * (d * (d * 3)) := by
  have step (t : Triple) (ht : t ∈ templates f) : (expand (index f,t)).length ≤ d * (d * 3) := by
    obtain ⟨p,x,y⟩ := t
    obtain ⟨r,hr,_,inX,inY⟩ := templates_mem.mp ht
    by_cases same : x = y
    · simp [expand,same]
    · have left : (around (index f,x)).length ≤ d := by
        have present := occurs_names hr inX
        simpa only [around_exact present] using degree x present
      have right : (around (index f,y)).length ≤ d := by
        have present := occurs_names hr inY
        simpa only [around_exact present] using degree y present
      simpa [expand,same] using
        (join_bound p (around (index f,x)) (around (index f,y))).trans
          (Nat.mul_le_mul left (Nat.mul_le_mul_right 3 right))
  unfold pathMenu
  exact (List.length_flatMap_le step).trans (Nat.mul_le_mul_right _ (templates_bound width))

theorem offer_bound_when_shape {f : CNF Nat} {d : Nat} (shape : shapeCheck f = true)
    (degree : ∀ v ∈ f.distinctVars, (neighbors (deck f,v)).dedup.length ≤ d) :
    (offer f).length ≤
      ((f.length * 27) * (d * (d * 3)) + (f.length * 9) * (f.distinctVars.length * 3)) * 8 := by
  have width (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 :=
    Nat.le_of_eq (((shapeCheck_exact f).mp shape).1.1.1 r hr).1
  have names : (nameMenu f).length ≤ (localMenu f).length := by
    simp only [nameMenu,shape,ite_true]
    exact (List.dedup_sublist _).length_le.trans (List.length_filter_le ..)
  have localBound : (localMenu f).length ≤
      (f.length * 27) * (d * (d * 3)) + (f.length * 9) * (f.distinctVars.length * 3) := by
    rw [localMenu,List.length_append]
    exact Nat.add_le_add (pathMenu_bound width degree) (sharedMenu_bound width)
  have signs (t : Triple) (_ : t ∈ nameMenu f) : (signed t).length ≤ 8 := by
    rcases t with ⟨p,q,w⟩
    exact Nat.le_refl 8
  unfold offer
  exact (List.length_flatMap_le signs).trans (Nat.mul_le_mul_right _ (names.trans localBound))

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration
