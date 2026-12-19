import ResidualPrivateLinkSaturationDepth
import ReplayPrivateLinkComponents1587

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 2600000
set_option maxRecDepth 23500

def feedback : CNF Nat :=
  [[(0,true),(3,true),(4,true)],[(0,false),(1,true),(3,true)],
    [(1,false),(2,true),(4,true)],[(2,false),(5,true),(6,true)],
    [(3,false)],[(4,false)]]

private def first : CNF Nat := Projection.prepare feedback

theorem links_emerge :
    (links (CompanionCollapse.collapse feedback)).length = 3 ∧
    linkAt (CompanionCollapse.collapse feedback) 3 = none ∧
    linkAt (CompanionCollapse.collapse feedback) 4 = none ∧
    first.length = 3 ∧ (first.getD 2 []).length = 4 ∧
    (linkAt first 3).isSome = true ∧ (linkAt first 4).isSome = true ∧
    OrientedLinkBatch.Reduction.binary first = false := by
  decide +kernel

theorem feedback_binary :
    (Projection.reduce first).length = 1 ∧
    (prepare feedback).length = 1 ∧ ((prepare feedback).headD []).length = 2 ∧
    OrientedLinkBatch.Reduction.binary (prepare feedback) = true ∧ run feedback = some true := by
  decide +kernel

theorem path_width_stays :
    close Projection.Controls.path = Projection.reduce Projection.Controls.path ∧
    ((close Projection.Controls.path).headD []).length = 4 ∧
    links (close Projection.Controls.path) = [] := by
  decide +kernel

#eval
  let start := CompanionCollapse.collapse feedback
  (feedback.length,(links start).map Prod.fst,first,(links first).map Prod.fst,prepare feedback,run feedback)

#eval (close Projection.Controls.path,links (close Projection.Controls.path))

#eval
  let f := Depth.ladder 0 6
  let first := (f.length,(links f).length)
  let (_,revTrace) := (List.range 7).foldl
    (fun (s : CNF Nat × List (Nat × Nat)) _ =>
      let g := Projection.reduce s.1
      (g,(g.length,(links g).length) :: s.2)) (f,[first])
  (revTrace.reverse,close f)

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Controls
