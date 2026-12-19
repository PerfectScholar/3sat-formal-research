
import HallSplit
import ResidualChoiceHallInducedExact

namespace CanonicalResidual.Coverage.HallSplit

open Finset ChoiceCapacity.HallCore
open ConflictTransversal.ClassRelaxation ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

theorem within_eq {q q' : Input} (e : Extension (HallProbe.colors q) (HallProbe.colors q'))
    (cap : Nat) : within q cap = within q' cap := by
  apply Bool.eq_iff_iff.mpr
  rw [HallProbe.within_hall,HallProbe.within_hall]
  exact (e.within_iff (cap : Int)).symm

theorem measure_eq {q q' : Input} (e : Extension (HallProbe.colors q) (HallProbe.colors q'))
    (cap : Nat) : Deficit.measure q cap = Deficit.measure q' cap := by
  unfold Deficit.measure
  exact List.find?_congr (fun k _ => within_eq e k)

theorem lifted_core_exact {q q' : Input} (e : Extension (HallProbe.colors q) (HallProbe.colors q'))
    {d : Nat} (old : Maximum (HallProbe.colors q) (d : Int))
    {s : Finset (At q)} (hit : gap (HallProbe.colors q) s = (d : Int))
    (least : ∀ r, gap (HallProbe.colors q) r = (d : Int) → s ⊆ r) (i : At q') :
    i.val ∈ HallProbe.core q' d ↔ i ∈ e.lift s := by
  obtain ⟨lifted,smallest⟩ := e.least_core old hit least
  exact HallProbe.core_exact ((e.within_iff (d : Int)).mpr old.1) lifted smallest i

end CanonicalResidual.Coverage.HallSplit

#print axioms CanonicalResidual.Coverage.HallSplit.measure_eq
#print axioms CanonicalResidual.Coverage.HallSplit.lifted_core_exact

