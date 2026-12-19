import ResidualPhaseOneBitUpper
import ResidualPhaseUnaryPair

/-! The recognizer accepts the budget obstruction, and the one-bit bound decides the small case. -/
namespace CanonicalResidual.PhaseProfileBudget

open Cslib.Logic.PL

theorem family_unary_check (n : Nat) : PhaseProfiles.UnaryPair.check (family n,(0,1)) = some true := by
  let p : PairProjection.Input := (family n,(0,1))
  have shape : ∀ f ∈ JointPivot.pool p, ∀ r ∈ f, r.length ≤ 1 := by
    intro f hf
    simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact phases_unary n false false
    · exact phases_unary n false true
    · exact phases_unary n true false
    · exact phases_unary n true true
  have frame : PairProjection.outsideRows p = [] := by
    have partition := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
    change (PairProjection.localRows p ++ PairProjection.outsideRows p).length = (family n).length at partition
    have kept : PairProjection.localRows p = family n := family_local n
    rw [List.length_append,kept] at partition
    exact List.length_eq_zero_iff.mp (by omega)
  apply (PhaseProfiles.UnaryPair.check_of_unary p shape).mpr
  refine ⟨productSummary n,fun r hr => (product_width n r hr).le,fun a => ?_⟩
  have rel := (product_exact n a).trans (project_relation n a).symm
  change (productSummary n).eval a = true ↔ (PairProjection.project p).eval a = true at rel
  simpa only [PairProjection.project,frame,List.nil_append] using rel

theorem oneBit_at_two :
    (PairProjection.localRows (family 2,(0,1))).length = 7 ∧
    (selectorSummary 2 0).length = 6 ∧
    1 ∉ (selectorSummary 2 0).vars ∧
    (∀ a, ExistsBit (selectorSummary 2 0) 0 a ↔
      (PairProjection.project (family 2,(0,1))).eval a = true) := by
  refine ⟨by rw [family_budget],by rw [selector_count],?_,?_⟩
  · intro survives
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp survives
    exact (selector_literals 2 (List.mem_flatten.mpr ⟨r,hr,seen⟩)).2 rfl
  · intro a
    exact (selector_exact (fun i => (cell_away i).1) a).trans (project_relation 2 a).symm

theorem family_eight_clips :
    let tags := PhaseProfiles.UnaryPair.codes (family 8,(0,1))
    tags.length = 25 ∧ (PhaseProfiles.clipTypes 4 tags).length = 13 := by
  decide +kernel

private def allPhases : PairProjection.Input :=
  ([[(0,true),(1,true),(2,false)],[(0,true),(1,false),(3,false)],
    [(0,false),(1,true),(4,false)],[(0,false),(1,false),(5,false)]],(0,1))

private theorem phase_table :
    PairProjection.phase allPhases false false = [[(2,false)]] ∧
    PairProjection.phase allPhases false true = [[(3,false)]] ∧
    PairProjection.phase allPhases true false = [[(4,false)]] ∧
    PairProjection.phase allPhases true true = [[(5,false)]] := by decide

private theorem allPhases_unary :
    ∀ f ∈ JointPivot.pool allPhases, ∀ r ∈ f, r.length ≤ 1 := by
  obtain ⟨a,b,c,d⟩ := phase_table
  simp [JointPivot.pool,a,b,c,d]

private theorem allPhases_exact (a : Nat → Bool) :
    (PairProjection.localProjection allPhases).eval a = true ↔
      ∃ v ∈ ({2,3,4,5} : Finset Nat), a v = false := by
  obtain ⟨ff,ft,tf,tt⟩ := phase_table
  simp [PairProjection.localProjection,PairProjection.disjoin_eval,ff,ft,tf,tt,
    CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Finset.mem_insert,or_assoc]

theorem four_names_require_four (relation : (Nat → Bool) → Prop)
    (reads : ∀ a, relation a ↔ ∃ v ∈ ({2,3,4,5} : Finset Nat), a v = false) :
    ¬ PhaseProfiles.WidthRepresentable 3 relation := by
  rintro ⟨g,wide,form⟩
  have falsePositive : g.eval (fun _ => true) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let relevant : Finset Nat := {2,3,4,5}
    let used := (r.map Prod.fst).toFinset
    have bound : used.card ≤ 3 := (List.toFinset_card_le _).trans (by simpa using wide r hr)
    have four : relevant.card = 4 := by decide
    obtain ⟨v,member,away⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show used.card < relevant.card by omega)
    let model (w : Nat) := decide (w ≠ v)
    have yes : g.eval model = true := (form _).mpr ((reads _).mpr ⟨v,member,by simp [model]⟩)
    obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r hr)
    have diff : l.1 ≠ v := fun same => away (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,same⟩))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [model,diff] using lit⟩
  simpa using (reads _).mp ((form _).mp falsePositive)

theorem unary_check_rejects_width_four :
    PhaseProfiles.UnaryPair.check allPhases = some false := by
  have yesGate : PhaseProfiles.UnaryPair.widthTest allPhases = true := by
    simpa [PhaseProfiles.UnaryPair.widthTest,List.all_eq_true] using allPhases_unary
  have noTrue := (PhaseProfiles.UnaryPair.check_of_unary allPhases allPhases_unary).not.mpr
    (four_names_require_four _ allPhases_exact)
  rw [PhaseProfiles.UnaryPair.check,ite_eq_left yesGate] at noTrue ⊢
  exact congrArg some (Bool.eq_false_iff.mpr fun h => noTrue (congrArg some h))

end CanonicalResidual.PhaseProfileBudget

#print axioms CanonicalResidual.PhaseProfileBudget.family_unary_check
#print axioms CanonicalResidual.PhaseProfileBudget.oneBit_at_two
#print axioms CanonicalResidual.PhaseProfileBudget.family_eight_clips
#print axioms CanonicalResidual.PhaseProfileBudget.unary_check_rejects_width_four
