import ResidualSignedTableDenseContract

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned.Fixture

open Cslib.Logic.PL Cslib.Complexity
open TernaryMixedRelation (groupRows nameAt)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1000000

def good : CNF Nat := dense []
def opposed : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]
def bad : CNF Nat := good ++ opposed

private def labelsOf (f : CNF Nat) : List (List Nat) := f.map (List.map Prod.fst)

private theorem good_support : [0,1,2] ∈ labelsOf good := by
  have listed : (0,1,2) ∈ Padding.triples := by decide
  have one : PolarityChange.row mask (triple 0 1 2 false true false) ∈ lock 0 1 2 :=
    List.mem_map_of_mem List.mem_cons_self
  exact List.mem_map_of_mem (lock_listed listed one)

theorem same_support (ns : List Nat) : ns ∈ labelsOf bad ↔ ns ∈ labelsOf good := by
  rw [labelsOf,bad,List.map_append,List.mem_append]
  constructor
  · rintro (old | extra)
    · exact old
    · have equal : ns = [0,1,2] := by simpa [opposed,labelsOf] using extra
      exact equal.symm ▸ good_support
  · exact Or.inl

private theorem bad_active {v : Nat} (hv : v ∈ bad.distinctVars) : v ∈ good.distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨s,hs,names⟩ := List.mem_map.mp ((same_support _).mp (List.mem_map_of_mem hr))
  have listed : v ∈ s.map Prod.fst := by rw [names]; exact List.mem_map_of_mem hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp listed
  exact active hs hl'

theorem fixed_both (b : Bool) :
    UniformAutarky.step good b = good ∧ UniformAutarky.step bad b = bad := by
  refine ⟨uniform_stable [] b,UniformAutarky.fixed_of_monochromatic ?_ b⟩
  intro v used sign
  obtain ⟨r,hr,hl,mono⟩ := monochromatic [] v
    (CNF.mem_distinctVars.mp (bad_active (CNF.mem_distinctVars.mpr used))) sign
  exact ⟨r,List.mem_append_left _ hr,hl,mono⟩

private theorem empty_shape : Ternary ([] : CNF Nat) := fun _ h => (List.not_mem_nil h).elim

private theorem good_shape : Ternary good := board_shape empty_shape
private theorem bad_shape : Ternary bad := by
  intro r hr
  rcases List.mem_append.mp hr with core | extra
  · exact good_shape _ core
  · simp only [opposed,List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl <;> decide

theorem previous_selects_no_region : select good = none ∧ select bad = none := by
  refine ⟨region_declines empty_shape,select_none bad_shape ?_⟩
  intro e
  obtain ⟨h,hOff,linked,miss⟩ := dense_robust [] e
  refine ⟨h,hOff,?_,?_⟩
  · intro v live away diff
    obtain ⟨r,hr,l,hl,m,hm,eqL,eqM,off⟩ := linked v (bad_active live) away diff
    exact ⟨r,List.mem_append_left _ hr,l,hl,m,hm,eqL,eqM,off⟩
  · intro p
    obtain ⟨r,hr,away,off⟩ := miss p
    exact ⟨r,List.mem_append_left _ hr,away,off⟩

private theorem good_board_sat : (board good).Satisfiable := by
  let a := onHub (fun _ => false) true
  have go : good.eval a = true := attachment_eval [] _ _
  exact ⟨a,board_sound go⟩

theorem good_contracts : normal good = [] :=
  (contracts_to_source good_board_sat).trans rfl

private theorem group_bad : ¬ (groupRows bad (0,1,2)).Satisfiable := by
  rintro ⟨a,ha⟩
  have blocks (x y z : Nat) (listed : (x,y,z) ∈ Padding.triples)
      (same : AffineScopedShortening.order3 (x,y,z) = (0,1,2)) :
      (lock x y z).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp ha _ (TernaryMixedRelation.row_in_group.mpr
      ⟨List.mem_append_left _ (lock_listed listed hr),(scope_of_names (lock_names hr)).trans (congrArg some same)⟩)
  have h01 := (lock_eval 0 1 2 a).mp (blocks 0 1 2 (by decide) rfl)
  have h02 := (lock_eval 0 2 1 a).mp (blocks 0 2 1 (by decide) rfl)
  have upper : Clause.eval a [(0,true),(1,true),(2,true)] = true :=
    (CNF.eval_eq_true_iff ..).mp ha _ (TernaryMixedRelation.row_in_group.mpr
      ⟨List.mem_append_right _ List.mem_cons_self,rfl⟩)
  have lower : Clause.eval a [(0,false),(1,false),(2,false)] = true :=
    (CNF.eval_eq_true_iff ..).mp ha _ (TernaryMixedRelation.row_in_group.mpr
      ⟨List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩)
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp_all [PolarityChange.assignment,mask,signedValue,Clause.eval_cons,Literal.eval]

theorem bad_board_rejects : TwoSAT.solve (board bad) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp h
  have scope : (0,1,2) ∈ TernaryMixedRelation.scopes bad :=
    TernaryMixedRelation.scopes_mem.mpr ⟨by decide,_,List.mem_append_right _ List.mem_cons_self,rfl⟩
  have left := learned_relation (e := (0,1,false)) scope (by decide)
    (fun v hv => (group_bad ⟨v,hv⟩).elim) model
  have right := learned_relation (e := (0,1,true)) scope (by decide)
    (fun v hv => (group_bad ⟨v,hv⟩).elim) model
  change a 0 = a 1 at left
  change a 0 = !a 1 at right
  exact (show ∀ b : Bool,b ≠ !b by decide) _ (left.symm.trans right)

theorem new_answers : attemptCNF good = some true ∧ attemptCNF bad = some false := by
  constructor
  · have two := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨board_width good,good_board_sat⟩
    simp only [attemptCNF,useBoard,two,ite_true,
      show normalFor good (board good) = normal good from rfl,good_contracts]
    decide +kernel
  · simp only [attemptCNF,useBoard,bad_board_rejects,Bool.false_eq_true,ite_false]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned.Fixture

