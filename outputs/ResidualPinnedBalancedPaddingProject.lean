import ResidualPinnedBalancedPadding

namespace CanonicalResidual.PinnedBalancedPadding

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open DenseLinearPadding (home localName)
open BinaryOneHotShortening (base base_width)

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000

private abbrev lift := TemplatePadding.lift Balanced.template

private theorem lift_home (a : Nat → Bool) (v : Nat) : lift a (home v) = a v := by
  have modZero : home v % 16 = 0 := by unfold home; omega
  have divide : home v / 16 = v := by unfold home; omega
  simp [lift,TemplatePadding.lift,modZero,divide]

private theorem lift_local (a : Nat → Bool) (v k : Nat) (scope : k < 9) :
    lift a (localName v k) = (if k = 0 then a v else Balanced.template.value k) := by
  by_cases zero : k = 0
  · subst k
    simpa only [localName,Nat.add_zero,ite_true] using lift_home a v
  · have remainder : localName v k % 16 = k := by unfold localName home; omega
    simp [lift,TemplatePadding.lift,remainder,zero]

theorem blocks_model (roots : List Nat) (ps : Row) (a : Nat → Bool) :
    CNF.eval (lift a) (roots.flatMap (settled ps)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
  rw [Clause.eval_relabel]
  have goodness : (block (phase ps v)).eval (lift a ∘ localName v) = true := by
    have same : (block (phase ps v)).eval (lift a ∘ localName v) =
        (block (phase ps v)).eval (fun k => if k = 0 then a v else Balanced.template.value k) := by
      apply CNF.eval_congr
      intro k occurring
      obtain ⟨q,listed,b,hit⟩ := CNF.mem_vars.mp occurring
      exact lift_local a v k ((block_row_shape _ listed).2 (k,b) hit)
    exact same.trans (block_model (phase ps v) (a v))
  exact (CNF.eval_eq_true_iff ..).mp goodness s hs

private theorem supplied_projection (main extra : Rows) (a : Nat → Bool)
    (liftGood : extra.eval (lift a) = true) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (main.relabel home ++ extra).eval b = true) ↔ main.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    have same : lift a ∘ home = a := funext (lift_home a)
    refine ⟨lift a,same,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same]
    exact ⟨good,liftGood⟩

theorem restricted_project (f : Rows) (ps : Row) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (restrict f ps).eval b = true) ↔ (f.restrictList ps).eval a = true := by
  rw [restrict_view]
  exact supplied_projection _ _ a (blocks_model f.distinctVars ps a)

theorem short_view (f : Rows) (ps : Row) :
    base (restrict f ps) =
      (base (f.restrictList ps)).relabel home ++ base (f.distinctVars.flatMap (settled ps)) := by
  have size (r : Row) : (r.relabel home).length = r.length := by simp [Clause.relabel]
  simp [base,restrict_view,List.filter_append,CNF.relabel,List.filter_map,Function.comp_def,size]

theorem short_project (f : Rows) (ps : Row) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (base (restrict f ps)).eval b = true) ↔
      (base (f.restrictList ps)).eval a = true := by
  rw [short_view]
  apply supplied_projection
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp (blocks_model f.distinctVars ps a) r (List.mem_filter.mp hr).1

theorem restricted_sat (f : Rows) (ps : Row) :
    (restrict f ps).Satisfiable ↔ (f.restrictList ps).Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    exact ⟨a ∘ home,(restricted_project f ps _).mp ⟨a,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,model⟩ := (restricted_project f ps a).mpr good
    exact ⟨b,model⟩

theorem short_solve (f : Rows) (ps : Row) :
    TwoSAT.solve (base (restrict f ps)) = TwoSAT.solve (base (f.restrictList ps)) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwoSAT.solve_eq_true_iff,TwoSAT.solve_eq_true_iff,and_iff_right (base_width _),and_iff_right (base_width _)]
  constructor
  · rintro ⟨a,good⟩
    exact ⟨a ∘ home,(short_project f ps _).mp ⟨a,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,model⟩ := (short_project f ps a).mpr good
    exact ⟨b,model⟩

theorem min_width_transfer {f : Rows} {ps : Row}
    (wide : ∀ r ∈ f.restrictList ps,2 ≤ r.length) :
    ∀ r ∈ restrict f ps,2 ≤ r.length := by
  intro r used
  rw [restrict_view] at used
  rcases List.mem_append.mp used with original | extra
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp original
    simpa only [Clause.relabel,List.length_map] using wide q hq
  · obtain ⟨v,_,localHit⟩ := List.mem_flatMap.mp extra
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp localHit
    simpa only [Clause.relabel,List.length_map] using (block_row_shape _ hq).1

theorem prepare_fixed (f : Rows) (ps : Row) : PureSweep.prepare (restrict f ps) = restrict f ps :=
  PureSweep.prepare_of_both (restricted_both f ps)

#print axioms restricted_project
#print axioms short_view
#print axioms short_project
#print axioms restricted_sat
#print axioms short_solve
#print axioms min_width_transfer
#print axioms prepare_fixed

end CanonicalResidual.PinnedBalancedPadding
