import ResidualAffineCoverGuardScopePairSharedNative
import ResidualAffineCoverGuardScopePairBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support_mem)
open Linear (Nonzero query pad pad_linear pad_poly pad_sat pad_nonempty)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift shift_good make)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Gadget gadget_exists)

set_option maxRecDepth 12700
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime

theorem hits_empty_iff (f : CNF Nat) : hits f = [] ↔ ScopePair.pick f = none := by
  constructor
  · intro empty
    apply (ScopePair.pick_none f).mpr
    intro c hc d hd
    cases got : pairTwo (c,d) with
    | none => rfl
    | some a =>
      have mem : ((c,d),a) ∈ hits f := hits_mem.mpr ⟨hc,hd,got⟩
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim
  · intro misses
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro h seen
    obtain ⟨left,right,got⟩ := hits_mem.mp seen
    rw [(ScopePair.pick_none f).mp misses _ left _ right] at got
    contradiction

theorem linear_stalls {f : CNF Nat} (shape : HornPair.LinearThree f) (nonempty : f ≠ []) :
    run f = none := by
  have exactThree := CoveredPivot.Linear.exact_three shape
  have linear : HornPair.LinearThree (shift f) :=
    relabel_linear shape (name := (· + 1)) (fun _ _ same => Nat.add_right_cancel same)
  have good := shift_good exactThree
  have nz : Nonzero (shift f) := by
    intro c hc zero
    obtain ⟨l,used,eq⟩ := support_mem.mp zero
    have check := List.all_eq_true.mp (good.2 c hc) l used
    simp [eq] at check
  have empty := (hits_empty_iff _).mpr (ScopePair.pick_linear_none linear nz)
  have compileEmpty : compile (shift f) = ([],((shift f).map make).dedup) := by
    simp [compile,assemble,empty,marked]
  have decision : AffineCoverPairClosure.run (compile (shift f)) =
      AffineCoverPairClosure.run (query (shift f)) := by
    rw [compileEmpty]
    exact AffineCoverPairClosure.run_same_membership [] (fun _ => List.mem_dedup)
  rw [run,ite_eq_left ((EUThreeSAT.syntaxCheck_iff _).mpr exactThree),decision]
  exact AffineCoverPairClosure.run_encoded_nonempty exactThree nonempty

def Declined (f : CNF Nat) : Prop := f.IsExactThreeDistinct ∧ run f = none

def declinedSAT : Set (CNF Nat) := {f | Declined f ∧ f.Satisfiable}

private def image (g : Gadget) (f : CNF Nat) : CNF Nat := pad (Encoding.reduce g f)

private theorem image_exact (g : Gadget) (f : CNF Nat) :
    Declined (image g f) ∧ ((image g f).Satisfiable ↔ f ∈ EUThreeSAT) := by
  have linear := pad_linear (Encoding.reduce_shape g f).1.1
  exact ⟨⟨CoveredPivot.Linear.exact_three linear,linear_stalls linear (pad_nonempty _)⟩,
    (pad_sat _).trans (Encoding.reduce_exact g f)⟩

theorem declined_npComplete : NPComplete encCNF declinedSAT := by
  obtain ⟨g⟩ := gadget_exists
  have reduction : ComputableInPolyTime (image g) encCNF encCNF :=
    pad_poly.comp (Encoding.reduce_poly g)
  have lower : NPHard encCNF declinedSAT :=
    EUThreeSAT_npHard.trans ⟨image g,reduction,fun f =>
      ((and_iff_right (image_exact g f).1).trans (image_exact g f).2).symm⟩
  let check (f : CNF Nat) := EUThreeSAT.syntaxCheck f && (run f == none)
  have recognizer : ComputableInPolyTime check encCNF encBool :=
    bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (beq run_poly (const none))
  have yes (f : CNF Nat) : check f = true ↔ Declined f := by
    simp [check,Declined,EUThreeSAT.syntaxCheck_iff,Bool.and_eq_true]
  have upper : PolyTimeReducible encCNF encCNF declinedSAT EUThreeSAT := by
    refine ⟨fun f => if check f then f else ([[]] : CNF Nat),recognizer.ite id' (const [[]]),?_⟩
    intro f
    change (Declined f ∧ f.Satisfiable) ↔ (if check f then f else [[]]) ∈ EUThreeSAT
    cases status : check f with
    | true =>
      have ready := (yes f).mp status
      change (Declined f ∧ f.Satisfiable) ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨ready,h.2⟩⟩
    | false =>
      have no : ¬ Declined f := fun h => Bool.false_ne_true (status.symm.trans ((yes f).mpr h))
      simp [no,EUThreeSAT,CNF.IsExactThreeDistinct,Clause.IsExactThreeDistinct]
  exact ⟨upper.mem_NP EUThreeSAT_npComplete.1,lower⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared

