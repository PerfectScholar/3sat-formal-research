import ResidualChainResourceDemandTrimNative
import ResidualChainResourceHardnessNative
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem fixed_of_equal_lengths (table : CNF Nat) (rows : Demands) (k : Nat)
    (uniform : ∀ r ∈ rows,r.length = k) : trim table rows = rows := by
  apply List.filter_eq_self.mpr
  intro r hr
  by_cases removes : discharge table rows r = true
  · obtain ⟨a,ha,b,hb,less,_,_⟩ := discharge_iff.mp removes
    rw [uniform a ha,uniform r hr] at less
    exact (Nat.lt_irrefl k less).elim
  · simp [removes]

theorem exact_three_fixed (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
    trimmed (Hardness.encode f) = demands (Hardness.encode f) := by
  apply fixed_of_equal_lengths _ _ 3
  intro r hr
  rw [Hardness.demands_encode] at hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  simpa using (shape c hc).1

def FixedSAT : Set (CNF Nat) := {f | checked f = true ∧ (∀ r ∈ f,r.length ≤ 3) ∧
  trimmed f = demands f ∧ f.Satisfiable}

theorem fixed_hard : NPHard encCNF FixedSAT := by
  let encodeFixed (f : CNF Nat) := if EUThreeSAT.syntaxCheck f then Hardness.encode f else [[]]
  have native : ComputableInPolyTime encodeFixed encCNF encCNF :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite Hardness.encode_poly (const [[]])
  refine EUThreeSAT_npHard.trans ⟨encodeFixed,native,?_⟩
  intro f
  by_cases yes : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp yes
    have code : encodeFixed f = Hardness.encode f := by simp [encodeFixed,yes]
    rw [code]
    constructor
    · intro model
      exact ⟨Hardness.checked_encode f,Hardness.width_encode f,exact_three_fixed f shape,
        (Hardness.encode_sat f).mpr model.2⟩
    · intro model
      exact ⟨shape,(Hardness.encode_sat f).mp model.2.2.2⟩
  · have code : encodeFixed f = [[]] := by simp [encodeFixed,yes]
    have notSource : f ∉ EUThreeSAT := fun good => yes ((EUThreeSAT.syntaxCheck_iff f).mpr good.1)
    have notFixed : encodeFixed f ∉ FixedSAT := by
      rw [code]
      intro model
      simpa [CNF.Satisfiable,CNF.eval_cons] using model.2.2.2
    simp [notSource,notFixed]

end CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim
