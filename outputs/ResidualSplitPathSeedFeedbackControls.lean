import ResidualSplitPathSeedFeedbackCoverage
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity

private def wiring : CNF Nat :=
  [[(1000,false),(2000,true)],[(2000,true),(3000,false)],[(3000,true),(1000,true)]]

private def padding (enabled : Bool) (x y z : Nat) : CNF Nat :=
  [[(x,true),(1000,true),(2000,true)],[(x,false),(1000,false),(2000,true)],
   [(y,true),(2000,true),(3000,true)],[(y,false),(2000,!enabled),(3000,true)],
   [(z,true),(3000,true),(1000,true)],[(z,false),(3000,false),(1000,true)],
   [(1000,!enabled),(3000,true),(x,true)],
   [(1000,false),(4000,true),(y,true)],[(4000,false),(1000,true)],
   [(1000,false),(5000,true),(z,true)],[(5000,false),(1000,true)]]

private def exterior : CNF Nat :=
  [[(11,true)],[(11,false)],[(12,true)],[(12,false)],[(13,true)],[(13,false)]]

private def small (enabled : Bool) : CNF Nat :=
  wiring ++ padding enabled 11 12 13 ++ [[(1000,true)],[(2000,true)],[(3000,true)]] ++ exterior

private def smallResidual : CNF Nat := exterior
private def scope : List Nat := [1000,2000,3000,4000,5000]

private def round (n : Nat) : SeedAutarky.Marks :=
  let ctx := SeedBoundary.setup (small true)
  (grow ctx)^[n] (initial ctx (1000,true))

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem feedback_reaches_two_successive_new_choices :
    (3000,true) ∉ SeedAutarky.trace (small true) (1000,true) ∧
    (3000,true) ∉ round 1 ∧ (3000,true) ∈ round 2 ∧
    (4000,true) ∉ round 2 ∧ (4000,true) ∈ round 3 := by
  decide +kernel

theorem feedback_erases_where_single_trace_stalls :
    SeedBoundary.erasedNames (small true) = [] ∧ erase (small true) = smallResidual := by
  decide +kernel

theorem same_support_without_the_signed_trigger_stalls :
    (small true).map (List.map Prod.fst) = (small false).map (List.map Prod.fst) ∧
    passes (small false) scope = true ∧ erasedNames (small false) = [] := by
  decide +kernel

private def ports : List Nat := [17,2,105,31]
private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true
private def pristine : CNF Nat := toThreeSAT source
private def links : List Nat := SplitPath.candidates pristine
private def noise : CNF Nat := wiring ++ padding true (links.getD 0 0) (links.getD 1 0) (links.getD 2 0)
private def raw : CNF Nat := noise ++ pristine

private def visible (missing v : Nat) : Bool :=
  let pair := pristine.getD (2*(missing/2)) [] ++ pristine.getD (2*(missing/2)+1) []
  !((pair.find? (fun l => l.1 == v)).getD (0,true)).2

private def deletionAssignment (missing v : Nat) : Bool :=
  if scope.contains v then true
  else if (ports.map (2*·)).contains v then visible missing v
  else
    match (List.range source.length).find? (fun j => (pristine.getD (2*j) []).contains (v,true)) with
    | none => false
    | some j =>
      if j == missing/2 then missing % 2 == 1
      else !(Clause.eval (visible missing) ((pristine.getD (2*j) []).filter fun l =>
        (ports.map (2*·)).contains l.1))

private theorem deletion_certificates :
    ((List.range pristine.length).all fun i =>
      CNF.eval (deletionAssignment i) (raw.filter (· != pristine.getD i []))) = true := by
  decide +kernel

private theorem core_critical : ∀ r ∈ pristine, CNF.Satisfiable (raw.filter (· != r)) := by
  intro r hr
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨within,eq⟩ := List.getElem?_eq_some_iff.mp h
  have rowAt : pristine.getD i [] = r := (List.getD_eq_getElem _ _ within).trans eq
  have checked := List.all_eq_true.mp deletion_certificates i (List.mem_range.mpr within)
  rw [rowAt] at checked
  exact ⟨_,checked⟩

private theorem pristine_rejected : SplitPath.attempt pristine = some false := by
  decide +kernel

private theorem raw_unsat : ¬ raw.Satisfiable := by
  intro ⟨a,yes⟩
  have old : pristine.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp yes r (List.mem_append_right noise hr)
  exact Bool.noConfusion ((SplitPath.attempt_sound pristine_rejected).mpr ⟨a,old⟩)

private theorem one_seed_certifies_scope : component (SeedBoundary.setup raw) (1000,true) = scope ∧
    passes raw scope = true := by
  decide +kernel

theorem feedback_restores_split_formula : erase raw = pristine := by
  have seed : (1000,true) ∈ (SeedBoundary.setup raw).1.2 := by decide +kernel
  have picked : scope ∈ selected raw := List.mem_filter.mpr
    ⟨List.mem_dedup.mpr (List.mem_map.mpr ⟨_,seed,one_seed_certifies_scope.1⟩),one_seed_certifies_scope.2⟩
  have allGone : scope ⊆ erasedNames raw := fun _ hv => List.mem_flatten.mpr ⟨scope,picked,hv⟩
  have noiseCovered : noise.all (TwoTerminal.touches scope) = true := by decide +kernel
  have gone : TwoTerminal.outsideRows noise (erasedNames raw) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨l,hl,live⟩ := (TwoTerminal.touches_iff ..).mp (List.all_eq_true.mp noiseCovered r hr)
    have yes := (TwoTerminal.touches_iff (erasedNames raw) r).mpr ⟨l,hl,allGone live⟩
    simp [yes]
  exact erase_eq_essential_core raw_unsat (by decide +kernel) core_critical gone

theorem feedback_rejects_split_formula : attempt raw = some false := by
  apply attempt_of_erased_reject
  rw [feedback_restores_split_formula]
  exact SeedBoundary.attempt_extends (PairBoundary.attempt_extends (BinaryAutarky.attempt_extends
    (ComponentPeel.attempt_extends (Subsumption.attempt_extends pristine_rejected))))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback.Controls
