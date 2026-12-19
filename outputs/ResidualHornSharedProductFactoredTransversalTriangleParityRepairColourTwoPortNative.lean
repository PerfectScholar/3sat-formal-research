import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulationNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPort
import ResidualColourTwoPortDiscoveryNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConditionalMass (surviving)
open ColourApexFold (Edge)
open ColourApexFold.TwoPortProjection (Proposal Enclosed interior exterior interior_poly exterior_poly)
open ColourApexFold.TwoPortProjection.Discovery (eligibleRegion_exact locate locate_sound locate_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime

abbrev Counter := ColourGraph × Edge × Bool → Option Nat

def ExactCounter (localCount : Counter) : Prop :=
  ∀ {g e same n} (ports : Ports g e),
    localCount (g,e,same) = some n → n = phaseCount ports same

private abbrev Reports := (Option Nat × Option Nat) × (Option Nat × Option Nat)

private def report (p : Reports) : Option Nat :=
  if p.1.1.isSome && p.1.2.isSome && p.2.1.isSome && p.2.2.isSome then
    some (combine (p.1.1.getD 0) (p.1.2.getD 0) (p.2.1.getD 0) (p.2.2.getD 0))
  else none

private def reports (localCount : Counter) (p : Proposal) : Reports :=
  let left := interior p.1 p.2.1 p.2.2
  let right := exterior p.1 p.2.2
  ((localCount (left,p.2.1,true),localCount (left,p.2.1,false)),
    (localCount (right,p.2.1,true),localCount (right,p.2.1,false)))

def countAt (localCount : Counter) (p : Proposal) : Option Nat :=
  report (reports localCount p)

theorem count_at_exact {localCount : Counter} {p : Proposal} {n : Nat}
    (exact : ExactCounter localCount) (closed : Enclosed p.1 p.2.1 p.2.2)
    (hit : countAt localCount p = some n) : n = (colourings p.1).card := by
  cases a : localCount (interior p.1 p.2.1 p.2.2,p.2.1,true) <;>
    cases b : localCount (interior p.1 p.2.1 p.2.2,p.2.1,false) <;>
    cases c : localCount (exterior p.1 p.2.2,p.2.1,true) <;>
    cases d : localCount (exterior p.1 p.2.2,p.2.1,false) <;>
    simp [countAt,reports,report,a,b,c,d] at hit
  rw [← hit,exact (innerPorts _ _ _) a,exact (innerPorts _ _ _) b,
    exact (outerPorts closed) c,exact (outerPorts closed) d]
  exact (two_port_count closed).symm

def countGraph (cap : Nat) (localCount : Counter) (g : ColourGraph) : Option Nat :=
  (locate cap g).bind fun found => countAt localCount (g,found)

theorem count_graph_exact {localCount : Counter} {g : ColourGraph} {cap n : Nat}
    (exact : ExactCounter localCount) (hit : countGraph cap localCount g = some n) :
    n = (colourings g).card := by
  obtain ⟨found,hcut,hcount⟩ := Option.bind_eq_some_iff.mp hit
  exact count_at_exact exact (eligibleRegion_exact.mp (locate_sound hcut)).2 hcount

def countColourTwoPortCNF (cap : Nat) (localCount : Counter) (f : CNF Nat) : Option Nat :=
  (readColourGraph (paritySource f)).bind (countGraph cap localCount)

theorem count_colour_two_port_cnf_exact {localCount : Counter} {f : CNF Nat} {cap n : Nat}
    (exact : ExactCounter localCount) (hit : countColourTwoPortCNF cap localCount f = some n) :
    n = (surviving (XORSAT.labels (paritySource f).1).toFinset (paritySource f).1 (paritySource f).2).card := by
  obtain ⟨g,decoded,computed⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,scope,_,_⟩ := read_colour_checked decoded
  rw [same]
  exact (count_graph_exact exact computed).trans
    (exact_survival_counts_colourings scope (read_raw_colour_incident decoded)).symm

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev R := encPair E V
private abbrev Q := encPair H R
private abbrev A := encOption N
private abbrev J := encPair H (encPair E B)
private abbrev K := encPair (encPair A A) (encPair A A)
private abbrev C := encCNF

private theorem report_poly : ComputableInPolyTime report K A := by
  let p := id' (encIn := K)
  let a := p.fst'.fst'
  let b := p.fst'.snd'
  let c := p.snd'.fst'
  let d := p.snd'.snd'
  let ready := bool_and' (bool_and' (bool_and' (optionIsSome a) (optionIsSome b)) (optionIsSome c)) (optionIsSome d)
  let zero := const (encIn := K) (encOut := N) 0
  let yes := binary_mul'
    (binary_mul' (const (encOut := N) 3) (optionGetDWithInput a zero)) (optionGetDWithInput c zero)
  let no := binary_mul'
    (binary_mul' (const (encOut := N) 6) (optionGetDWithInput b zero)) (optionGetDWithInput d zero)
  exact ready.ite ((optionSome N).comp (binary_add' yes no)) (const (encOut := A) none)

private theorem reports_poly {localCount : Counter} (localTime : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (reports localCount) Q K := by
  let p := id' (encIn := Q)
  let testTrue := p.snd'.fst'.prod (const (encOut := B) true)
  let testFalse := p.snd'.fst'.prod (const (encOut := B) false)
  exact ((localTime.comp (interior_poly.prod testTrue)).prod
      (localTime.comp (interior_poly.prod testFalse))).prod
    ((localTime.comp (exterior_poly.prod testTrue)).prod (localTime.comp (exterior_poly.prod testFalse)))

theorem count_graph_poly {localCount : Counter} (cap : Nat)
    (localTime : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (countGraph cap localCount) H A :=
  (optionElimWithInput (body := fun g found => countAt localCount (g,found)) (locate_poly cap) (const (encOut := A) none)
    (report_poly.comp (reports_poly localTime))).of_enc_eq
      (fun g => by unfold countGraph; cases locate cap g <;> rfl)

theorem count_colour_two_port_cnf_poly {localCount : Counter} (cap : Nat)
    (localTime : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (countColourTwoPortCNF cap localCount) C A :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => countGraph cap localCount g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := A) none)
    ((count_graph_poly cap localTime).comp (snd C H))).of_enc_eq
      (fun f => by unfold countColourTwoPortCNF; simp only [Function.comp_apply]; cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount
