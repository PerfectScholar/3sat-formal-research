import ResidualBorrowedCoverRepairHardness
import ResidualBorrowedCoverObstructionsNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions.Budget

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19000
set_option maxHeartbeats 1000000

private abbrev V := Cslib.Complexity.Graph
private abbrev N := encNat
private abbrev B := encBool
private abbrev Y := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Names := encList N
private abbrev PairN := encPair N N
private abbrev E := encList PairN
private abbrev A := encPair E Names
private abbrev BlockInput := (List (Nat × Nat) × List Nat) × Nat
private abbrev C := encPair A N
private abbrev W := encPair Y L
private abbrev Ws := encList W

abbrev encRepair : RepairInput ↪ List Bool := encPair F N

def raw (x : VertexCoverInstance) : RepairInput := (instanceRows x.graph,x.k)

def reduce (x : VertexCoverInstance) : RepairInput :=
  if BudgetHardness.budgetFits x then raw x else raw BudgetHardness.rejectingSource

theorem reduction_exact (x : VertexCoverInstance) : reduce x ∈ RepairWithin ↔ x ∈ VertexCover := by
  have bound (z : VertexCoverInstance) : BudgetHardness.budgetFits z = true ↔ z.k ≤ z.graph.vertices.toFinset.card := by
    have equal : z.graph.vertices.dedup.toFinset = z.graph.vertices.toFinset := by ext v; simp
    have count := List.toFinset_card_of_nodup (List.nodup_dedup z.graph.vertices)
    rw [equal] at count
    simp [BudgetHardness.budgetFits,← count]
  by_cases ok : BudgetHardness.budgetFits x = true
  · rw [reduce,ite_eq_left ok]
    exact repair_equivalence x ((bound x).mp ok)
  · rw [reduce,ite_eq_right ok]
    rw [show raw BudgetHardness.rejectingSource ∈ RepairWithin ↔ BudgetHardness.rejectingSource ∈ VertexCover
      from repair_equivalence _ (by decide)]
    exact iff_of_false BudgetHardness.rejecting_source_is_no
      (fun hit => ok ((bound x).mpr (mem_VertexCover_iff_exists_card_le.mp hit).1))

private theorem base_key_poly : ComputableInPolyTime baseKey N N := binary_mul' (const 2) id'

private theorem guard_key_poly : ComputableInPolyTime guardKey N N := binary_add' base_key_poly (const 1)

private theorem name_poly : ComputableInPolyTime headName N N := binary_mul' (const 3) id'

private theorem keys_poly : ComputableInPolyTime keys encGraph Names := by
  have verts : ComputableInPolyTime (fun g : V => g.vertices) encGraph Names := by fun_prop
  let declared := (map base_key_poly).comp ((AutarkyProfile.dedup_poly N).comp verts)
  let many := unary_add' ((length_list N).comp verts) (const 1)
  let guards := (map (guard_key_poly.comp unary_to_binary)).comp (unary_range' many)
  exact listAppend' declared guards

private theorem demand_poly : ComputableInPolyTime demand N R := by
  let one := name_poly.prod (const (encOut := B) true)
  let extra (i : Nat) := (binary_add' name_poly (const i)).prod (const (encOut := B) true)
  exact cons' one (cons' (extra 1) (cons' (extra 2) (const [])))

private theorem denial_poly : ComputableInPolyTime (fun p : Nat × Nat => denial p.1 p.2) PairN R := by
  let lit := name_poly.prod (const (encOut := B) false)
  exact cons' (lit.comp (fst N N)) (cons' (lit.comp (snd N N)) (const []))

private theorem forbidden_poly :
    ComputableInPolyTime (fun p : (List (Nat × Nat) × Nat) × Nat => forbidden p.1.1 p.1.2 p.2)
      (encPair (encPair E N) N) B := by
  let ctx := fst (encPair E N) N
  let a := ctx.snd'
  let b := snd (encPair E N) N
  let left := binary_div' a (const 2)
  let right := binary_div' b (const 2)
  let even := beq (binary_mod' a (const 2)) (const 0)
  let alsoEven := beq (binary_mod' b (const 2)) (const 0)
  let edge := bool_or' (contains ctx.fst' (left.prod right)) (contains ctx.fst' (right.prod left))
  exact bool_and' (bool_not.comp (beq a b)) (bool_not.comp (bool_and' (bool_and' even alsoEven) edge))

set_option maxHeartbeats 240000 in
attribute [local irreducible] denial forbidden in
private theorem one_block_poly :
    ComputableInPolyTime (fun p : BlockInput =>
      (p.1.2.filter (forbidden p.1.1 p.2)).map (denial p.2)) C F := by
  let testArgs := fst C N
  let read := (testArgs.fst'.fst'.prod testArgs.snd').prod (snd C N)
  have kept : ComputableInPolyTime (fun p : BlockInput => p.1.2.filter (forbidden p.1.1 p.2)) C Names :=
    filterWithInput (test := fun (p : BlockInput) b => forbidden p.1.1 p.2 b)
      (fst A N).snd' (forbidden_poly.comp read)
  have emit : ComputableInPolyTime (fun p : BlockInput × Nat => denial p.1.2 p.2) (encPair C N) R :=
    denial_poly.comp ((fst C N).snd'.prod (snd C N))
  exact mapWithInput (f := fun (p : BlockInput) b => denial p.2 b) kept emit

attribute [local irreducible] keys demand denial in
theorem instance_rows_poly : ComputableInPolyTime instanceRows encGraph F := by
  have edges : ComputableInPolyTime (fun g : V => g.edges) encGraph E := by fun_prop
  let demands := (map demand_poly).comp keys_poly
  let build := flatMapWithInput
    (f := fun (p : List (Nat × Nat) × List Nat) a => (p.2.filter (forbidden p.1 a)).map (denial a))
    (snd E Names) one_block_poly
  exact listAppend' demands (build.comp (edges.prod keys_poly))

theorem reduction_poly : ComputableInPolyTime reduce encVertexCoverInstance encRepair := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have count : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  exact BudgetHardness.budget_fits_poly.ite ((instance_rows_poly.comp graph).prod count)
    (const (raw BudgetHardness.rejectingSource))

theorem reduction_has_model (x : VertexCoverInstance) :
    (reduce x).1.eval (fun v => v%3 == 1) = true := by
  unfold reduce
  split <;> exact instance_has_model _

theorem reduction_width_legal (x : VertexCoverInstance) :
    ∀ row ∈ (reduce x).1, (row.length = 2 ∨ row.length = 3) ∧ legalRow row = true := by
  unfold reduce
  split <;> exact width_legal _

def checkRepair (p : RepairInput × List Nat) : Bool :=
  decide (p.2.length ≤ p.1.2) &&
    ChoiceMatching.verified (collisions p.1.1) (ChoiceMatching.tags (collisions p.1.1) (retained p.1.1 p.2))

theorem check_repair_exact (p : RepairInput × List Nat) :
    checkRepair p = true ↔ p.2.length ≤ p.1.2 ∧ Repairs p.1.1 p.2 := by
  refine ⟨?_,?_⟩
  · intro checked
    obtain ⟨limit,verified⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨of_decide_eq_true limit,_,(ChoiceMatching.verified_iff ..).mp verified⟩
  · rintro ⟨limit,_,shape⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true limit,ChoiceMatching.discovers_scheme shape⟩

private theorem pool_poly : ComputableInPolyTime pool F Ws := by
  have positive : ComputableInPolyTime positiveRow R B :=
    allWithInput (test := fun (_ : Clause') (l : Literal Nat) => l.2)
      (id' (encIn := R)) (snd R L).snd'
  exact ChoicePair.options_poly.comp ((zipIdx R).comp (filter positive))

private theorem retained_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => retained p.1 p.2) (encPair F Names) Ws :=
  filterWithInput (test := fun (p : Rows × List Nat) (a : Pick) => !p.2.contains a.2.1)
    (pool_poly.comp (fst F Names))
    (bool_not.comp (contains (fst (encPair F Names) W).snd' (snd (encPair F Names) W).snd'.fst'))

attribute [local irreducible] retained in
theorem check_repair_poly : ComputableInPolyTime checkRepair (encPair encRepair Names) B := by
  let input := fst encRepair Names
  let names := snd encRepair Names
  let limit := binary_le' (unary_to_binary.comp ((length_list N).comp names)) input.snd'
  let table := ChainMatching.Resources.collisionTable_poly.comp input.fst'
  let listed := retained_poly.comp (input.fst'.prod names)
  have verify := ChoiceMatching.verified_poly.comp (table.prod (ChoiceMatching.tags_poly.comp (table.prod listed)))
  exact bool_and' limit verify

private theorem offered_name {f : Rows} {d : Pick} (h : d ∈ pool f) : d.2.1 ∈ f.vars := by
  obtain ⟨i,used⟩ := ChainMatching.Resources.option_index.mp h
  have row : (groups f)[d.1] ∈ groups f := List.getElem_mem i
  exact CNF.mem_vars.mpr ⟨_,(List.mem_filter.mp row).1,d.2.2,used⟩

private theorem retain_filter_same (f : Rows) (removed : List Nat) :
    retained f (removed.toFinset.filter (· ∈ f.vars)).toList = retained f removed := by
  unfold retained
  apply List.filter_congr
  intro d hd
  have used := offered_name hd
  simp [used]

theorem repair_mem_NP : RepairWithin ∈ NP encRepair := by
  have inventory : ComputableInPolyTime (fun p : RepairInput => p.1.vars) encRepair Names :=
    (CNF.computableInPolyTime_vars N).comp (fst F N)
  have valid := mem_NP_of_subsetWitness
    (P := fun p s => s.card ≤ p.2 ∧ Repairs p.1 s.toList)
    inventory check_repair_poly (fun p l distinct _ => by
      rw [check_repair_exact,List.toFinset_card_of_nodup distinct]
      have same : retained p.1 l.toFinset.toList = retained p.1 l := by
        unfold retained
        simp
      unfold Repairs
      rw [same])
  convert valid using 1
  ext p
  constructor
  · rintro ⟨removed,budget,color,shape⟩
    let chosen := removed.toFinset.filter (· ∈ p.1.vars)
    have small : chosen.card ≤ removed.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le removed)
    refine ⟨chosen,fun v hv => (Finset.mem_filter.mp hv).2,small.trans budget,color,?_⟩
    simpa only [chosen,retain_filter_same] using shape
  · rintro ⟨chosen,_,budget,repairs⟩
    exact ⟨chosen.toList,by simpa using budget,repairs⟩

theorem repair_npHard : NPHard encRepair RepairWithin :=
  VertexCover_npHard.trans ⟨reduce,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem repair_npComplete : NPComplete encRepair RepairWithin := ⟨repair_mem_NP,repair_npHard⟩

theorem P_eq_NP_of_uniform_repair (answer : RepairInput → Bool)
    (time : ComputableInPolyTime answer encRepair encBool)
    (correct : ∀ p, (∀ row ∈ p.1, (row.length = 2 ∨ row.length = 3) ∧ legalRow row = true) →
      p.1.Satisfiable → (answer p = true ↔ p ∈ RepairWithin)) {Z : Type} (enc : Z ↪ List Bool) :
    P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨answer ∘ reduce,time.comp reduction_poly,?_⟩
  intro x
  exact ((correct (reduce x) (reduction_width_legal x) ⟨_,reduction_has_model x⟩).trans (reduction_exact x)).symm

#print axioms reduction_exact
#print axioms reduction_poly
#print axioms reduction_has_model
#print axioms reduction_width_legal
#print axioms check_repair_exact
#print axioms check_repair_poly
#print axioms repair_npHard
#print axioms repair_npComplete
#print axioms P_eq_NP_of_uniform_repair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions.Budget
