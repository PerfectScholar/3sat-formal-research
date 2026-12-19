import ResidualChoiceBundleAnchorCapacityNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (Gate equation)

def gates : List Gate := [(1,2,3,true),(1,4,5,false),(2,4,6,false),(3,5,6,false)]

def source : CNF Nat := [
  [(1,true),(2,true),(3,true)],
  [(1,false),(2,false),(3,true)],
  [(1,false),(2,true),(3,false)],
  [(1,true),(2,false),(3,false)],
  [(1,false),(4,true),(5,true)],
  [(1,true),(4,false),(5,true)],
  [(1,true),(4,true),(5,false)],
  [(1,false),(4,false),(5,false)],
  [(2,false),(4,true),(6,true)],
  [(2,true),(4,false),(6,true)],
  [(2,true),(4,true),(6,false)],
  [(2,false),(4,false),(6,false)],
  [(3,false),(5,true),(6,true)],
  [(3,true),(5,false),(6,true)],
  [(3,true),(5,true),(6,false)],
  [(3,false),(5,false),(6,false)]
]

def expanded : Input := SeparateRows.fromThreeSAT source

theorem shape : Shape expanded := (SeparateRows.fromThreeSAT_shape source).1

theorem separated : SeparateRows.Separated expanded := (SeparateRows.fromThreeSAT_shape source).2

private theorem odd_boundary : ¬ XORSAT.Satisfiable (gates.map equation) := by
  rintro ⟨assignment,valid⟩
  have p₁ := valid (equation (1,2,3,true)) (by decide)
  have p₂ := valid (equation (1,4,5,false)) (by decide)
  have p₃ := valid (equation (2,4,6,false)) (by decide)
  have p₄ := valid (equation (3,5,6,false)) (by decide)
  cases h₁ : assignment 1 <;> cases h₂ : assignment 2 <;> cases h₃ : assignment 3 <;>
    cases h₄ : assignment 4 <;> cases h₅ : assignment 5 <;> cases h₆ : assignment 6 <;>
    simp_all [equation,AffineEquation.Holds,Bool.add_eq_xor]

theorem affine_rejects : AffineCertificate.reject source = true := by
  have found : gates.all (fun g => (AffineCertificate.rows g).all source.contains) = true := by
    decide +kernel
  exact AffineCertificate.reject_of_rows (fun g hg c hc =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp found g hg) c hc)) odd_boundary

theorem source_unsatisfiable : ¬ source.Satisfiable :=
  AffineCertificate.reject_sound affine_rejects

theorem source_not_ThreeSAT : source ∉ ThreeSAT := fun yes => source_unsatisfiable yes.2

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

