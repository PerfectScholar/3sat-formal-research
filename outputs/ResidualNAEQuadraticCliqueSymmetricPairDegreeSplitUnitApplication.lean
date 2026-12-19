import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitSize

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open Cslib Cslib.Logic.PL Cslib.Complexity
open Iteration (Feasible)

set_option maxHeartbeats 1900000

def unitEnergyFrame (e : Energy) : Energy × List Key :=
  unitFrame (activateEnergy (Budget.normalize e))

theorem unit_energy_frame_exact (e : Energy) : Feasible (unitEnergyFrame e).1 ↔ Feasible e :=
  (unit_frame_exact (fun d hd => (activated_positive (Budget.normalize e) d hd).le)).trans
    ((activated_negative_iff (Budget.normalize e)).trans (Budget.normalize_feasible e))

def unitFormulaFrame (f : CNF Nat) : Energy × List Key := unitEnergyFrame (Residual.source f).2

theorem unit_formula_frame_exact (f : CNF Nat) :
    Feasible (unitFormulaFrame f).1 ↔ f ∈ NAEEUThreeSAT :=
  (unit_energy_frame_exact (Residual.source f).2).trans (Residual.source_exact f)

theorem unit_formula_frame_sparse (f : CNF Nat) : SparseFrame (unitFormulaFrame f) :=
  unit_frame_sparse (activateEnergy (Budget.normalize (Residual.source f).2))

theorem arbitrary_threeSAT_unit_image : ∃ red : CNF Nat → Energy × List Key,
    ∀ f, SparseFrame (red f) ∧ (f ∈ ThreeSAT ↔ Feasible (red f).1) := by
  obtain ⟨nae,_,exactNAE⟩ := NAEEUThreeSAT_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  refine ⟨unitFormulaFrame ∘ nae,fun f => ?_⟩
  exact ⟨unit_formula_frame_sparse _,(exactNAE f).trans (unit_formula_frame_exact _).symm⟩

private theorem output_mass_dominates (m : Model) : magnitude m ≤ Budget.mass (output m).1 := by
  let spl := split m
  have large : magnitude (lifted m) ≤ magnitude spl := by
    simp only [spl,split,magnitude,List.map_append,List.sum_append]
    omega
  have upperLock : Budget.edgeMass (spl.1.map lockRow) = 2*(spl.1.map fun r => r.2.natAbs).sum := by
    simp only [Budget.edgeMass,List.map_map,Function.comp_def,lockRow,uniformRow,Int.natAbs_mul,
      show (-2 : Int).natAbs = 2 from rfl,List.sum_map_mul_left]
  have upperBond : Budget.edgeMass (spl.2.flatMap bondRows) = 4*Budget.edgeMass spl.2 := by
    simp only [Budget.edgeMass,Recover.Articulation.sum_flat]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [bondRows,DensePairs.SoftLock.PairBand.linkRows,uniformRow,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.natAbs_neg]
    omega
  rw [magnitude_lifted] at large
  change magnitude m ≤ (constant spl.1-1).natAbs+Budget.edgeMass (compile spl)
  simp only [compile,Budget.edgeMass,List.map_append,List.sum_append]
  change magnitude m ≤ (constant spl.1-1).natAbs+(Budget.edgeMass (spl.1.map lockRow)+
    Budget.edgeMass (spl.2.flatMap bondRows))
  rw [upperLock,upperBond]
  change magnitude m ≤ magnitude spl at large
  change magnitude m ≤ (constant spl.1-1).natAbs+(2*(spl.1.map fun r => r.2.natAbs).sum+
    4*(spl.2.map fun r => r.2.natAbs).sum)
  change magnitude m ≤ (spl.1.map fun r => r.2.natAbs).sum+(spl.2.map fun r => r.2.natAbs).sum at large
  exact large.trans ((show _ + _ ≤ 2*(spl.1.map fun r => r.2.natAbs).sum+
    4*(spl.2.map fun r => r.2.natAbs).sum by omega).trans (Nat.le_add_left _ _))

theorem unit_formula_mass_cap (f : CNF Nat) :
    magnitude (activateEnergy (Budget.normalize (Residual.source f).2)) ≤
      activatedMassCap (4*(Residual.source f).1) := by
  have cap := activated_mass_cap (Fixed.normalize_canonical (Residual.source f).2)
    ((Budget.transport_mass [] (Residual.source f).2).trans (Residual.source_budget f))
  exact (output_mass_dominates _).trans cap

def pairedModel (w : Int) : Model := ([(0,1),(1,1)],[((0,1),w)])

private theorem pair_charges (w : Int) : ∀ d ∈ (pairedModel w).1, 0 ≤ d.2 := by
  intro d hd
  simp only [pairedModel,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl <;> norm_num

theorem opposite_unit_frames :
    Feasible (unitFrame (pairedModel (-3))).1 ∧ ¬Feasible (unitFrame (pairedModel (-2))).1 := by
  constructor
  · apply (unit_frame_exact (pair_charges _)).mpr
    exact ⟨fun _ => 1,fun _ => .inr (.inr rfl),by decide⟩
  · intro h
    obtain ⟨s,_,negative⟩ := (unit_frame_exact (pair_charges _)).mp h
    have exactForm : energy (pairedModel (-2)) s = (s 0-s 1)^2 := by
      simp only [energy,pairedModel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,unary,bond]
      ring
    rw [exactForm] at negative
    exact (not_lt_of_ge (sq_nonneg _)) negative

def frameCounts (m : Model) : Nat × Nat := ((unitFrame m).1.2.length,(unitFrame m).2.length)

#print axioms unit_energy_frame_exact
#print axioms unit_formula_frame_exact
#print axioms unit_formula_frame_sparse
#print axioms arbitrary_threeSAT_unit_image
#print axioms unit_formula_mass_cap
#print axioms opposite_unit_frames

#eval frameCounts (pairedModel (-3))
#eval frameCounts (pairedModel (-2))

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
