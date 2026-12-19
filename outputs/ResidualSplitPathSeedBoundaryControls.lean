import ResidualSplitPathSeedBoundary
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary.Controls

open Cslib.Logic.PL Cslib.Complexity

private def path (closed : Bool) : CNF Nat :=
  [[(1000,false),(2000,true)],[(2000,!closed),(3000,closed)],[(3000,!closed),(1000,true)]]

private def padding (x y z : Nat) : CNF Nat :=
  [[(x,true),(1000,true),(2000,true)],[(x,false),(1000,false),(2000,true)],
   [(y,true),(2000,true),(3000,true)],[(y,false),(2000,false),(3000,true)],
   [(z,true),(3000,true),(1000,true)],[(z,false),(3000,false),(1000,true)],
   [(1000,false),(4000,true),(x,true)],[(4000,false),(1000,true)],
   [(1000,false),(5000,true),(y,true)],[(5000,false),(1000,true)]]

private def outside : CNF Nat :=
  [[(11,true)],[(11,false)],[(12,true)],[(12,false)],[(13,true)],[(13,false)]]

private def small (closed : Bool) : CNF Nat := path closed ++ padding 11 12 13 ++ outside

set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

theorem trace_needs_more_internal_assignments :
    (SeedAutarky.markNames (SeedAutarky.trace (small true) (1000,true))).Perm [1000,2000,3000] ∧
    SeedAutarky.passes (small true) (SeedAutarky.trace (small true) (1000,true)) = false ∧
    passes (small true) (component (setup (small true)) (1000,true)) = true := by
  decide +kernel

theorem combined_exclusions_recover_hidden_region :
    SeedAutarky.domain (small true) = [] ∧ PairBoundary.erasedNames (small true) = [] ∧
    erase (small true) = outside := by
  decide +kernel

theorem same_support_different_signs_can_hide_a_region :
    (small true).map (List.map Prod.fst) = (small false).map (List.map Prod.fst) ∧
    passes (small false) [1000,2000,3000,4000,5000] = true ∧
    erasedNames (small false) = [] := by
  decide +kernel

private def ports : List Nat := [17,2,105,31]
private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true
private def pristine : CNF Nat := toThreeSAT source
private def links : List Nat := SplitPath.candidates pristine
private def noise : CNF Nat :=
  path true ++ padding (links.getD 0 0) (links.getD 1 0) (links.getD 2 0)
private def raw : CNF Nat := noise ++ pristine
private def interior : List Nat := [1000,2000,3000,4000,5000]

private def visible (missing v : Nat) : Bool :=
  let pair := pristine.getD (2*(missing/2)) [] ++ pristine.getD (2*(missing/2)+1) []
  !((pair.find? (fun l => l.1 == v)).getD (0,true)).2

private def withoutRowAssignment (missing v : Nat) : Bool :=
  if interior.contains v then true
  else if (ports.map (2*·)).contains v then visible missing v
  else
    match (List.range source.length).find? (fun j => (pristine.getD (2*j) []).contains (v,true)) with
    | none => false
    | some j =>
      if j == missing/2 then missing % 2 == 1
      else !(Clause.eval (visible missing) ((pristine.getD (2*j) []).filter fun l =>
        (ports.map (2*·)).contains l.1))

private theorem row_deletion_certificates :
    ((List.range pristine.length).all fun i =>
      CNF.eval (withoutRowAssignment i) (raw.filter (· != pristine.getD i []))) = true := by
  decide +kernel

private theorem pristine_rejected : SplitPath.attempt pristine = some false := by
  decide +kernel

private theorem raw_unsat : ¬ raw.Satisfiable := by
  intro ⟨a,yes⟩
  have source : pristine.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp yes r (List.mem_append_right noise hr)
  exact Bool.noConfusion ((SplitPath.attempt_sound pristine_rejected).mpr ⟨a,source⟩)

private theorem interior_certificate : component (setup raw) (1000,true) = interior ∧
    passes raw interior = true := by
  decide +kernel

theorem seed_combination_restores_split_clauses : erase raw = pristine := by
  have seed : (1000,true) ∈ (setup raw).1.2 := by decide +kernel
  have picked : interior ∈ selected raw := List.mem_filter.mpr
    ⟨List.mem_dedup.mpr (List.mem_map.mpr ⟨_,seed,interior_certificate.1⟩),interior_certificate.2⟩
  have allGone : interior ⊆ erasedNames raw :=
    fun _ hv => List.mem_flatten.mpr ⟨interior,picked,hv⟩
  have touchesNoise : noise.all (TwoTerminal.touches interior) = true := by decide +kernel
  have gone : TwoTerminal.outsideRows noise (erasedNames raw) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨l,hl,live⟩ := (TwoTerminal.touches_iff ..).mp (List.all_eq_true.mp touchesNoise r hr)
    have seen := (TwoTerminal.touches_iff (erasedNames raw) r).mpr ⟨l,hl,allGone live⟩
    simp [seen]
  have sub : (erase raw).Sublist pristine := by
    change ((noise ++ pristine).filter fun r => !TwoTerminal.touches (erasedNames raw) r).Sublist pristine
    rw [List.filter_append]
    change (TwoTerminal.outsideRows noise (erasedNames raw) ++ _).Sublist pristine
    rw [gone,List.nil_append]
    exact List.filter_sublist
  have retains : pristine ⊆ erase raw := by
    intro r hr
    by_contra lost
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨within,eq⟩ := List.getElem?_eq_some_iff.mp h
    have rowAt : pristine.getD i [] = r := (List.getD_eq_getElem _ _ within).trans eq
    have certified := List.all_eq_true.mp row_deletion_certificates i (List.mem_range.mpr within)
    rw [rowAt] at certified
    have m : (erase raw).eval (withoutRowAssignment i) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro s hs
      have used := (erase_sublist raw).subset hs
      have diff : s ≠ r := fun eq => lost (eq ▸ hs)
      exact (CNF.eval_eq_true_iff ..).mp certified s (List.mem_filter.mpr ⟨used,bne_iff_ne.mpr diff⟩)
    exact raw_unsat ((erase_sat raw).mp ⟨_,m⟩)
  have distinct : pristine.Nodup := by decide +kernel
  exact sub.eq_of_length (Nat.le_antisymm sub.length_le (distinct.length_le_of_subset retains))

private theorem prior_entry_declines : PairBoundary.attempt raw = none := by
  have initial : Subsumption.attempt raw = none := by decide +kernel
  have strictOwners : ComponentPeel.reduced raw = raw := by decide +kernel
  have degreeMasks : BinaryAutarky.erase raw = raw := by decide +kernel
  have pairMasks : PairBoundary.erase raw = raw := by decide +kernel
  simp [PairBoundary.attempt,BinaryAutarky.attempt,ComponentPeel.attempt,
    initial,strictOwners,degreeMasks,pairMasks]

theorem seed_combination_strictly_extends_split_entry :
    PairBoundary.attempt raw = none ∧ attempt raw = some false := by
  exact ⟨prior_entry_declines,attempt_of_erased_reject (by
    rw [seed_combination_restores_split_clauses]
    exact PairBoundary.attempt_extends (BinaryAutarky.attempt_extends
      (ComponentPeel.attempt_extends (Subsumption.attempt_extends pristine_rejected))))⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary.Controls
