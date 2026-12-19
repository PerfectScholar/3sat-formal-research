import ResidualColourNeighbourhoodBoundaryNAEFanoClosure

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

open Cslib.Logic.PL
open CanonicalResidual.LiteralSelector.NAEMotif (neg)

set_option maxRecDepth 22000
set_option maxHeartbeats 25000000

private def source : Formula := [[(0,true),(1,true),(2,true)]]

private def wiredControl : Formula := LinearWires.wired source

private def scattered : Site := ((73,608,10), (11,931,35,182))

private def gateCase (s : Site) : Row := [(s.1.1,true),(s.1.2.2,true),(39,true)]

private def flippedRows (f : Formula) : Formula := f.reverse.map (fun r => (r.map neg).reverse)

private def permuted : Formula := (gateCase scattered) :: flippedRows (body scattered)

private def aliased : Site := ((73,73,10),scattered.2)

private def equalPorts : Formula := gateCase aliased :: body aliased

private def leaked : Formula := [(scattered.2.1,true),(26,false),(41,true)] :: permuted

private def inconsistent : Formula := [(scattered.1.1,true),(scattered.1.2.1,true)] :: permuted

theorem checked_private_scope :
    (pick permuted).isSome = true ∧ close permuted = [] ∧ solve permuted = some true ∧
    pick leaked = none ∧ close leaked = leaked ∧ solve inconsistent = some false := by
  decide +kernel

theorem checked_shared_ports :
    (pick equalPorts).isSome = true ∧ close equalPorts = [] := by
  decide +kernel

theorem checked_earlier_fixed :
    wiredControl.length = 50 ∧ Quotient.Closure.close wiredControl = wiredControl := by
  have shape : source.IsExactThreeDistinct := (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  have linear : LinearRows source := by
    intro r hr q hq
    exact fun _ _ _ _ _ _ _ => (List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm
  exact ⟨by decide +kernel,wired_quotient_fixed shape linear⟩

theorem checked_full_contraction :
    close wiredControl = source.relabel primary ∧ solve wiredControl = some true := by
  set_option maxHeartbeats 85000000 in decide +kernel

#guard ((List.range 8).map (fun k => (step^[k] wiredControl).length)) == [50,43,36,29,22,15,8,1]

#print axioms checked_private_scope
#print axioms checked_shared_ports
#print axioms checked_earlier_fixed
#print axioms checked_full_contraction

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract
