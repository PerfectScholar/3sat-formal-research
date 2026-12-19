import ResidualConditionalHornTwoPinsDecision
import ResidualConditionalHornPairControls

namespace CanonicalResidual.ConditionalHornPairs
namespace TwoPins.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (clause)

set_option maxRecDepth 24500
set_option maxHeartbeats 10500000

def twoParents : Rows := ConditionalHornPairs.Controls.singleHost ++ ConditionalHornPairs.Controls.otherHost
def threeParents : Rows := twoParents ++ [[(0,true),(1,true),(4,true)]]
private abbrev pair := ConditionalHornPairs.Controls.pair

theorem distinct_tails_change_the_second_query :
    (branch (pack (recorded twoParents)) 2 true).contains (clause pair) = true ∧
    (branch (pack (recorded twoParents)) 3 true).contains (clause pair) = true ∧
    (branch (childData (pack (recorded twoParents)) 2 true) 3 true).contains (clause pair) = true ∧
    (branch (childData (compact (recorded twoParents)) 2 true) 3 true).contains (clause pair) = false ∧
    (branch (childData (compact (recorded twoParents)) 2 false) 3 true).contains (clause pair) = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem third_pin_can_distinguish_the_summary :
    (branch (childData (compact (recorded threeParents)) 2 true) 3 true).contains (clause pair) = true ∧
    (branch (advance (advance (compact (recorded threeParents)) 2 true) 3 true) 4 true).contains
      (clause pair) = true ∧
    (branch (advance (advance (recorded threeParents) 2 true) 3 true) 4 true).contains
      (clause pair) = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def connectedSwitch : Rows :=
  ConditionalHornPairs.Controls.switch ++
    CNF.relabel (fun v => v + 3) ConditionalHornPairs.Controls.switch ++ [[(2,true),(5,true)]]

theorem linked_switches_need_a_second_cut :
    decideSplit connectedSwitch = none ∧ search connectedSwitch = some true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem linked_switches_found_from_entry :
    run connectedSwitch = some true := by decide +kernel

#print axioms distinct_tails_change_the_second_query
#print axioms third_pin_can_distinguish_the_summary
#print axioms linked_switches_need_a_second_cut
#print axioms linked_switches_found_from_entry

end TwoPins.Controls
end CanonicalResidual.ConditionalHornPairs
