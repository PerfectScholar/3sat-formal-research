import ResidualSignedPacketClosureNative
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness

namespace CanonicalResidual.SignedPacket.Closure.Controls

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

/-- The first four rows hide equality of names 0 and 1. The last two use opposite copies. -/
def cascade : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,false),(1,true),(2,false)],
   [(0,true),(1,false),(3,true)],[(0,true),(1,false),(3,false)],
   [(4,true),(5,true),(0,true)],[(4,true),(5,true),(1,false)]]

private def terminal : CNF Nat := [[(4,true),(5,true)],[(4,true),(5,true)]]

theorem cascade_single_pass_stalls :
    SignedPacket.solve (BinaryQuotient.prepare cascade) = none ∧
      sweep (setup cascade) = setup cascade := by decide +kernel

theorem cascade_quotient_then_packet :
    BinaryQuotient.edges (setup cascade) ≠ [] ∧
      ClauseMinimum.narrow (advance (setup cascade)) = false ∧
      advance (advance (setup cascade)) = terminal := by decide +kernel

theorem cascade_decided : solve cascade = some true := by
  have fuel : rank cascade = 22+2 := by decide +kernel
  have idle : advance terminal = terminal := by decide +kernel
  have two : advance^[2] (setup cascade) = terminal := cascade_quotient_then_packet.2.2
  rw [solve,finish,fuel,Function.iterate_add_apply,two,Function.iterate_fixed idle]
  decide +kernel

theorem fano_fixed_and_undecided :
    finish NAE.fano = NAE.fano ∧ solve NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have initial : setup NAE.fano = NAE.fano := by decide +kernel
  have steady : advance NAE.fano = NAE.fano := by decide +kernel
  have stays : finish NAE.fano = NAE.fano := by rw [finish,initial,Function.iterate_fixed steady]
  have wide : decideNarrow NAE.fano = none := by decide +kernel
  exact ⟨stays,by simpa only [solve,stays] using wide,
    ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable⟩

end CanonicalResidual.SignedPacket.Closure.Controls
