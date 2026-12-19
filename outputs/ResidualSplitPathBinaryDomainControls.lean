import ResidualSplitPathBinaryDomainSound
import ResidualSplitPathSeedBoundaryNecessityControls

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundaryNecessity (target)
open BoundaryNecessity.Controls (guardedPairs)
open TwoTerminal (mem_local)
open AutarkyWidth (Autarky)

private def blocked := Hardness.construct guardedPairs
private def ctx := SeedBoundary.setup blocked
private def old := BranchAgreement.close ctx (0,true)
private def trial (b : Bool) := frame (compile blocked) (BranchAgreement.split ctx old (target,b))

private def core : CNF Nat :=
  [[(32,true),(35,true)],[(38,true),(41,true)],
   [(32,false),(30,true)],[(35,false),(33,true)],
   [(38,false),(36,true)],[(41,false),(39,true)],
   [(30,false),(36,false)],[(33,false),(36,false)],
   [(30,false),(39,false)],[(33,false),(39,false)]]

private theorem core_empty : ¬ core.Satisfiable := by
  rintro ⟨a,solves⟩
  simp [core,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    Bool.and_eq_true,Bool.or_eq_true] at solves
  have left : a 30 = true ∨ a 33 = true := by
    rcases solves.1 with h | h
    · exact .inl (by simpa [h] using solves.2.2.1)
    · exact .inr (by simpa [h] using solves.2.2.2.1)
  have right : a 36 = true ∨ a 39 = true := by
    rcases solves.2.1 with h | h
    · exact .inl (by simpa [h] using solves.2.2.2.2.1)
    · exact .inr (by simpa [h] using solves.2.2.2.2.2.1)
  rcases left with h | h <;> rcases right with k | k <;> simp [h,k] at solves

set_option maxRecDepth 28000 in
set_option maxHeartbeats 14000000 in
theorem pair_denials_recover_missed_boundary :
    target ∈ omissions ctx (compile blocked) old := by
  have low : (trial false).contains [(26,true)] = true ∧
      (trial false).contains [(26,false)] = true := by decide +kernel
  have high : core.all (trial true).contains = true := by decide +kernel
  have noLow : ¬ (trial false).Satisfiable := by
    rintro ⟨a,h⟩
    have pos := (CNF.eval_eq_true_iff ..).mp h _ (List.contains_iff_mem.mp low.1)
    have neg := (CNF.eval_eq_true_iff ..).mp h _ (List.contains_iff_mem.mp low.2)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at pos neg
    exact Bool.noConfusion (pos.symm.trans neg)
  have noHigh : ¬ (trial true).Satisfiable := by
    rintro ⟨a,h⟩
    apply core_empty
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    exact (CNF.eval_eq_true_iff ..).mp h r (List.contains_iff_mem.mp (List.all_eq_true.mp high r hr))
  have live : target ∈ ctx.2.2 := by decide +kernel
  exact List.mem_filter.mpr ⟨live,Bool.and_eq_true_iff.mpr
    ⟨(dead_exact ..).mpr noLow,(dead_exact ..).mpr noHigh⟩⟩

private def openPairs : CNF Nat :=
  [[(2,true),(3,true),(4,true)],[(2,true),(3,false),(4,true)],
   [(2,true),(3,true),(4,false)],[(2,true),(3,true),(4,false)]]

theorem same_support_can_keep_target :
    guardedPairs.map (List.map Prod.fst) = openPairs.map (List.map Prod.fst) ∧
    let f := Hardness.construct openPairs
    let c := SeedBoundary.setup f
    target ∉ omissions c (compile f) (BranchAgreement.close c (0,true)) := by
  refine ⟨rfl,?_⟩
  let f := Hardness.construct openPairs
  let c := SeedBoundary.setup f
  let d : List Nat := [0,1,2,3,8,11,13]
  have checked : passes f d = true := by decide +kernel
  obtain ⟨width,a,pays⟩ := passes_iff.mp checked
  have valid : Autarky f d.toFinset a := by
    intro r hr seen
    obtain ⟨l,hl,inside⟩ := seen
    obtain ⟨q,hq,seenQ,h⟩ := pays r (mem_local.mpr ⟨hr,l,hl,List.mem_toFinset.mp inside⟩)
    exact ⟨q,hq,List.mem_toFinset.mpr seenQ,h⟩
  have force {v : Nat} (member : v ∈ d) (unit : [(v,true)] ∈ f) : a v = true := by
    obtain ⟨l,hl,_,sign⟩ := pays _ (mem_local.mpr ⟨unit,(v,true),List.mem_cons_self,member⟩)
    rwa [List.mem_singleton.mp hl] at sign
  have root : 0 ∈ d := by decide
  have keep : target ∈ d := by decide
  have known := BranchAgreement.close_sound width valid (p := (0,true)) root (force root (by decide))
  exact fun bad => omissions_safe width valid known bad keep

private def forcedPair : CNF Nat := [[(1,true)],[(1,false),(2,true)]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem binary_scope_replayed :
    let d := region (SeedBoundary.setup forcedPair) (compile forcedPair) (1,true)
    d = [1,2] ∧ passes forcedPair d = true := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.Controls
