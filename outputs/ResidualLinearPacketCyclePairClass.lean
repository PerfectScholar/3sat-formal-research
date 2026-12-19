import ResidualLinearPacketCyclePairNative
import CslibFrontier.Computability.Complexity.CookLevin.Completeness

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

abbrev encPairMenus := encList (encPair (encPair (encPair encNat encNat) encBool)
  (encPair (encPair encNat encNat) encBool))

def pairedDomain (ms : Menus) : Bool :=
  decide (allEdges ms).Nodup && layoutCheck (Batch.fullBoard ms) (blocksFor (Batch.fullBoard ms))

def PairedMenuSAT : Set Menus := {ms | pairedDomain ms = true ∧ ∃ bits p, Fits (select ms bits) p}

def acceptedCNF (ms : Menus) : CNF Nat :=
  if pairedDomain ms then selector ms (blocksFor (Batch.fullBoard ms)) else [[]]

theorem acceptedCNF_exact (ms : Menus) : acceptedCNF ms ∈ SAT ↔ ms ∈ PairedMenuSAT := by
  change (acceptedCNF ms).Satisfiable ↔ pairedDomain ms = true ∧ ∃ bits p, Fits (select ms bits) p
  unfold acceptedCNF
  split
  · next ok =>
    have parts := Bool.and_eq_true_iff.mp ok
    simpa only [ok,true_and] using selector_satisfiable (of_decide_eq_true parts.1) (layoutCheck_exact.mp parts.2)
  · next bad =>
    constructor
    · rintro ⟨a,ha⟩
      have impossible := (CNF.eval_eq_true_iff _ _).mp ha [] (by simp)
      cases impossible
    · rintro ⟨h,_⟩
      exact (bad h).elim

theorem pairedDomain_poly : ComputableInPolyTime pairedDomain encPairMenus encBool := by
  have edges := Batch.allEdges_poly
  have unique := (Batch.nodup_poly (encPair encNat encNat)).comp edges
  have rows := Fundamental.build_poly.comp edges
  have blocks := blocksFor_poly.comp rows
  exact bool_and' unique (layoutCheck_poly.comp (rows.prod blocks))

theorem acceptedCNF_poly : ComputableInPolyTime acceptedCNF encPairMenus encCNF := by
  have rows := Fundamental.build_poly.comp Batch.allEdges_poly
  have blocks := blocksFor_poly.comp rows
  have formula := formula_poly.comp (Batch.catalogue_poly.prod blocks)
  exact pairedDomain_poly.ite formula (const [[]])

theorem paired_mem_NP : PairedMenuSAT ∈ NP encPairMenus := by
  have back : PolyTimeReducible encPairMenus encCNF PairedMenuSAT SAT :=
    ⟨acceptedCNF,acceptedCNF_poly,fun ms => (acceptedCNF_exact ms).symm⟩
  exact back.mem_NP CookLevin.SAT_npComplete.1

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch
