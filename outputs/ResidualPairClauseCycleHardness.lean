import ResidualPairClauseCycleRank
import ResidualPairClauseCycleNative
import ResidualLinearPacketCyclePairClass
import PvsNPNativeBridge

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

theorem widthCheck_exact (f : CNF Nat) : widthCheck f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
  simp [widthCheck]

def reduction (f : CNF Nat) : Menus :=
  if widthCheck f then cycleImage f else cycleImage [[]]

theorem cycleImage_domain (f : CNF Nat) (width : ∀ c ∈ f,c.length ≤ 3) : pairedDomain (cycleImage f) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true (menus_edges_nodup (compile f)),menus_layout (compile_labels_nodup f width)⟩

theorem reduction_domain (f : CNF Nat) : pairedDomain (reduction f) = true := by
  unfold reduction
  split
  · next h => exact cycleImage_domain f ((widthCheck_exact f).mp h)
  · exact cycleImage_domain [[]] (by simp)

theorem reduction_exact (f : CNF Nat) :
    (∃ bits p, Fits (select (reduction f) bits) p) ↔ f ∈ ThreeSAT := by
  unfold reduction
  split
  · next h =>
    have width := (widthCheck_exact f).mp h
    exact (cycleImage_exact f width).trans ⟨fun hs => ⟨width,hs⟩,And.right⟩
  · next h =>
    constructor
    · intro claims
      obtain ⟨a,ha⟩ := (cycleImage_exact [[]] (by simp)).mp claims
      have impossible := (CNF.eval_eq_true_iff _ _).mp ha [] (by simp)
      cases impossible
    · intro claims
      exact (h ((widthCheck_exact f).mpr claims.1)).elim

private theorem widthCheck_poly : ComputableInPolyTime widthCheck encCNF encBool := by
  let l := BatchBinary.encLit
  let c := BatchBinary.encRow
  have small := unary_le' (length_list l) (const (encOut := encUnary) 3)
  exact allWithInput (test := fun (_ : CNF Nat) row => decide (row.length ≤ 3))
    (id' (encIn := encCNF)) (small.comp (snd encCNF c))

theorem reduction_poly : ComputableInPolyTime reduction encCNF encPairMenus := by
  exact widthCheck_poly.ite cycleImage_poly (const (cycleImage [[]]))

theorem threeSAT_reduces_to_recognized : PolyTimeReducible encCNF encPairMenus ThreeSAT PairedMenuSAT := by
  refine ⟨reduction,reduction_poly,fun f => ?_⟩
  exact (reduction_exact f).symm.trans ⟨fun yes => ⟨reduction_domain f,yes⟩,And.right⟩

theorem recognized_npComplete : NPComplete encPairMenus PairedMenuSAT :=
  ⟨paired_mem_NP,ThreeSAT_npHard.trans threeSAT_reduces_to_recognized⟩

theorem P_eq_NP_of_recognized_solver (solve : Menus → Bool)
    (poly : ComputableInPolyTime solve encPairMenus encBool)
    (answer : ∀ ms, pairedDomain ms = true →
      (solve ms = true ↔ ∃ bits p, Fits (select ms bits) p))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ reduction) (poly.comp reduction_poly)
    (fun f => (answer _ (reduction_domain f)).trans (reduction_exact f)) enc

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
