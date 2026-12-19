import ResidualColourNeighbourhoodBoundaryNAEAffineGuideLimit
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideDecision
import ResidualColourNeighbourhoodBoundaryNAECoupledAutarkyControls

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity
open PrefixAutarky.PairChoices (template)
open CanonicalResidual.BinaryTorsoPath.Articulation (regions)

set_option maxRecDepth 27000
set_option maxHeartbeats 32000000

theorem template_control : undecidedRows template = template ∧ accepts template = true ∧
    reduce template = [] ∧ CoupledAutarky.inferredReduce template = template := by
  have pass : accepts template = true := by decide +kernel
  refine ⟨by decide +kernel,pass,?_,CoupledAutarky.prefix_control.2.2.1⟩
  have full : localBody template template.distinctVars = template := by decide +kernel
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r kept
  have raw := (TwoTerminal.mem_outside.mp kept).1
  have all : ∀ r ∈ template,r ∈ TwoTerminal.localRows template template.distinctVars := by decide +kernel
  exact accepted_rows_erased List.mem_cons_self (by simpa [acceptsScope,full] using pass) (all r raw) kept

private def firstTriple : Formula := [[(1,true),(2,true),(3,true)]]
private def secondTriple : Formula := [[(4,true),(5,true),(6,true)]]

theorem separate_control :
    accepts (firstTriple ++ secondTriple) = false ∧ reduce (firstTriple ++ secondTriple) = [] := by
  refine ⟨Bool.eq_false_of_not_eq_true (fun yes => ?_),by decide +kernel⟩
  exact independent_single_gate_impossible (f := firstTriple) (g := secondTriple)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (accepts_sound _ yes)

private def core : Formula := NAE.fanoTriples.map (List.map (·,true))

private def copies (n : Nat) : Formula :=
  (List.range n).flatMap fun i =>
    template.relabel (fun v => if v = 0 then 1 else if v = 1 then 9 else 10+7*i+(v-2))

private def wide : Formula := core ++ copies 2

private def branch : List Nat := ((regions (wide,1)).find? (fun h => h.contains 9)).getD []

theorem wide_scope_control : branch ∈ scopes wide ∧ branch.length = 15 ∧
    acceptsScope wide branch = true := by
  have port : 1 ∈ wide.distinctVars := by decide +kernel
  have localScope : branch ∈ regions (wide,1) := by decide +kernel
  refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨1,port,localScope⟩),
    by decide +kernel,by decide +kernel⟩

private theorem core_unsat : ¬ core.NAESatisfiable := fun model =>
  CappedCut.fano_padding_control.2.2.1 ((CappedCut.pad_sat ..).mpr model)

private theorem wide_unsat : ¬ wide.NAESatisfiable := by
  rintro ⟨a,model⟩
  exact core_unsat ⟨a,((FourBoundary.Affine.Joint.Mixed.nae_append ..).mp model).1⟩

private theorem copies_erased {r : Row} (row : r ∈ copies 2) : r ∉ reduce wide := by
  have every : ∀ r ∈ copies 2,r ∈ TwoTerminal.localRows wide branch := by decide +kernel
  exact accepted_rows_erased wide_scope_control.1 wide_scope_control.2.2 (every r row)

private theorem remain_core {r : Row} (row : r ∈ reduce wide) : r ∈ core :=
  (List.mem_append.mp ((TwoTerminal.mem_outside.mp row).1)).resolve_right (fun h => copies_erased h row)

private theorem core_remains {r : Row} (row : r ∈ core) : r ∈ reduce wide := by
  by_contra absent
  let witness (l : Row) (v : Nat) : Bool := (l.map Prod.fst).contains v
  have every : ∀ l ∈ core, CNF.evalNAE (witness l) (core.filter (fun r => r != l)) = true := by
    decide +kernel
  have outcome : (reduce wide).evalNAE (witness r) = true := (models_iff ..).mpr (fun k hk => by
    have diff : k ≠ r := fun eq => absent (eq ▸ hk)
    have listed : k ∈ core.filter (fun l => l != r) :=
      List.mem_filter.mpr ⟨remain_core hk,bne_iff_ne.mpr diff⟩
    exact (models_iff ..).mp (every r row) k listed)
  exact wide_unsat ((reduce_sat wide).mp ⟨witness r,outcome⟩)

theorem wide_reduction_control : wide.length = 25 ∧ reduce wide = core ∧ ¬ wide.NAESatisfiable := by
  refine ⟨rfl,?_,wide_unsat⟩
  change ((core ++ copies 2).filter (fun r => !TwoTerminal.touches (mask wide) r)) = core
  rw [List.filter_append]
  have gone : ((copies 2).filter (fun r => !TwoTerminal.touches (mask wide) r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r kept
    obtain ⟨src,off⟩ := List.mem_filter.mp kept
    exact copies_erased src (List.mem_filter.mpr ⟨List.mem_append_right _ src,off⟩)
  rw [gone,List.append_nil]
  apply List.filter_eq_self.mpr
  intro r used
  exact (List.mem_filter.mp (core_remains used)).2

theorem template_decision : solve template = some true := by
  have empty : close template = [] := by
    unfold close
    rw [show template.length = 8+1 by rfl,Function.iterate_succ_apply,template_control.2.2.1,
      Function.iterate_fixed (show reduce [] = [] from rfl)]
  simp [solve,finish,empty]

#eval (template.length,(reduce template).length,wide.length,branch.length,(reduce wide).length)

#print axioms template_control
#print axioms separate_control
#print axioms wide_scope_control
#print axioms wide_reduction_control
#print axioms template_decision

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
