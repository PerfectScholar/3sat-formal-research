import ResidualHornSharedProductFactoredTransversalTriangleParityDefectMatching

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
  (needsZero demand demands demand_eval demands_forward disjoint_choices_lift)

set_option maxRecDepth 15000
set_option maxHeartbeats 2300000

def ParityRepairShape (g : Equations) (a : Assignment) : Prop :=
  (∀ v, v ∉ (defectMenus g).flatten → a v = true) ∧
    ∀ row ∈ defectMenus g, ∀ x ∈ row, ∀ y ∈ row, a x = false → a y = false → x = y

private theorem shared_row_eq {g : Equations} (separate : (g.flatMap AffineEquation.vars).Nodup)
    {e d : Eqn} (he : e ∈ g) (hd : d ∈ g) {v : Nat} (left : v ∈ e.vars) (right : v ∈ d.vars) : e = d := by
  obtain ⟨i,hi,readE⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j,hj,readD⟩ := List.mem_iff_getElem.mp hd
  have order := (List.nodup_flatMap.mp separate).2
  by_cases same : i = j
  · subst j
    exact readE.symm.trans readD
  · rcases lt_or_gt_of_ne same with ij | ji
    · have apart := order.rel_getElem_of_lt hi hj ij
      rw [readE,readD] at apart
      exact (List.disjoint_left.mp apart left right).elim
    · have apart := order.rel_getElem_of_lt hj hi ji
      rw [readD,readE] at apart
      exact (List.disjoint_left.mp apart right left).elim

theorem canonical_parity_repair {g : Equations} {a : Assignment}
    (separate : (g.flatMap AffineEquation.vars).Nodup) (holds : g.Holds a) :
    ∃ b : Assignment, g.Holds b ∧ (∀ v, a v = true → b v = true) ∧ ParityRepairShape g b := by
  classical
  let candidates := g.filter needsZero
  have available (e : {e // e ∈ candidates}) : ∃ v ∈ e.val.vars, a v = false := by
    have listed : demand e.val ∈ demands g := List.mem_map_of_mem e.property
    exact (demand_eval _ _).mp ((CNF.eval_eq_true_iff ..).mp (demands_forward holds) _ listed)
  let chosen (e : {e // e ∈ candidates}) := (available e).choose
  have inside (e : {e // e ∈ candidates}) : chosen e ∈ e.val.vars := (available e).choose_spec.1
  have old (e : {e // e ∈ candidates}) : a (chosen e) = false := (available e).choose_spec.2
  let used (v : Nat) : Prop := ∃ e : {e // e ∈ candidates}, chosen e = v
  let seed (v : Nat) : Bool := decide (¬ used v)
  have demandsFit : (demands g).eval seed = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row usedRow
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp usedRow
    let d : {e // e ∈ candidates} := ⟨e,he⟩
    apply (demand_eval _ _).mpr
    refine ⟨chosen d,inside d,?_⟩
    exact decide_eq_false (fun absent => absent ⟨d,rfl⟩)
  obtain ⟨b,bFit,lift⟩ := disjoint_choices_lift separate demandsFit
  have needs (v : Nat) (hv : b v = false) : used v := by
    by_contra absent
    exact Bool.false_ne_true (hv.symm.trans (lift v (by simp [seed,absent])))
  have owner (e : {e // e ∈ candidates}) : e.val ∈ g := (List.mem_filter.mp e.property).1
  refine ⟨b,bFit,?_,?_,?_⟩
  · intro v av
    apply lift
    apply decide_eq_true
    rintro ⟨e,read⟩
    exact Bool.false_ne_true ((old e).symm.trans (read ▸ av))
  · intro v away
    cases bit : b v with
    | true => rfl
    | false =>
      obtain ⟨e,read⟩ := needs v bit
      exact (away (List.mem_flatten.mpr ⟨e.val.vars,List.mem_map_of_mem e.property,read ▸ inside e⟩)).elim
  · intro row hr x hx y hy zx zy
    obtain ⟨r,src,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ex,readX⟩ := needs x zx
    obtain ⟨ey,readY⟩ := needs y zy
    have hr' : r ∈ g := (List.mem_filter.mp src).1
    have sameX := shared_row_eq separate (owner ex) hr' (readX ▸ inside ex) hx
    have sameY := shared_row_eq separate (owner ey) hr' (readY ▸ inside ey) hy
    have equal : ex = ey := Subtype.ext (sameX.trans sameY.symm)
    exact readX.symm.trans (equal ▸ readY)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
