import ResidualTwoTerminalFloodEquality
import ResidualNAEWireRecovery

/-! Encoded recovery cost and coverage of the renamed equality-wire family. -/
namespace CanonicalResidual.TwoTerminal

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encRequest := encPair encCNF encEnds
private abbrev encOffer := encPair encRequest encNames

theorem flood_candidate_count (k : Nat) (f : CNF Nat) :
    ((endpointPairs f.distinctVars).map (fun b => (portRegions k f b).length)).sum = f.numVars ^ 3 := by
  simp [portRegions_length,endpointPairs,List.length_flatMap,List.map_const',CNF.length_distinctVars,
    pow_succ,Nat.mul_comm]

private theorem portFlood_poly (k : Nat) :
    ComputableInPolyTime (fun p : (CNF Nat × Ends) × Nat => flood k p.1.1 p.1.2 p.2)
      (encPair encRequest encNat) encNames := by
  let request := fst encRequest encNat
  let seed := snd encRequest encNat
  have params : ComputableInPolyTime (fun p : (CNF Nat × Ends) × Nat => (p.1.2,p.2))
      (encPair encRequest encNat) (encPair encEnds encNat) := request.snd'.prod seed
  have pack : ComputableInPolyTime (fun p : (CNF Nat × Ends) × Nat => (p.1.1,(p.1.2,p.2)))
      (encPair encRequest encNat) (encPair encCNF (encPair encEnds encNat)) := request.fst'.prod params
  exact ((flood_poly k).comp pack).of_enc_eq (fun _ => rfl)

private theorem portRegions_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => portRegions k p.1 p.2) encRequest (encList encNames) := by
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encEnds)
  have machine := mapWithInput (f := fun (p : CNF Nat × Ends) v => flood k p.1 p.2 v) names (portFlood_poly k)
  exact machine.of_enc_eq (fun _ => rfl)

private theorem phaseOffer_poly (k : Nat) (phase : Bool × Bool) :
    ComputableInPolyTime (fun p : (CNF Nat × Ends) × Names => phaseOffer k p.1.1 p.1.2 p.2 phase)
      encOffer encBool := by
  let request := fst encRequest encNames
  let interior := snd encRequest encNames
  let input := request.fst'.prod (request.snd'.prod interior)
  have test (p : Bool × Bool) : ComputableInPolyTime
      (fun i : (CNF Nat × Ends) × Names => rejectsPhase k i.1.1 i.1.2 i.2 p) encOffer encBool :=
    (Probe.scan_poly k).comp (specification_poly.comp (input.prod (const p)))
  exact bool_and' (bool_and' (bool_and' ((valid_poly k).comp input)
    (bool_not.comp (test (false,false)))) (bool_not.comp (test (true,true)))) (test phase)

private theorem firstOffering_poly (k : Nat) (phase : Bool × Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => firstOffering k p.1 p.2 phase)
      encRequest (encOption encNames) :=
  findWithInput (portRegions_poly k) (phaseOffer_poly k phase)

private theorem joinOffers_poly :
    ComputableInPolyTime (fun p : Option Names × Option Names => joinOffers p.1 p.2)
      (encPair (encOption encNames) (encOption encNames)) (encOption encNames) := by
  let opts := encOption encNames
  let input := encPair opts opts
  let arg := encPair input encNames
  have append : ComputableInPolyTime (fun p : (Option Names × Option Names) × Names =>
      p.1.2.map (p.2 ++ ·)) arg opts :=
    optionMapWithInput ((fst input encNames).snd')
      (listAppend' (fst arg encNames).snd' (snd arg encNames))
  have machine := optionElimWithInput
    (body := fun (p : Option Names × Option Names) ns => p.2.map (ns ++ ·))
    (fst opts opts) (const (none : Option Names)) append
  apply machine.of_enc_eq
  rintro ⟨u,v⟩
  cases u <;> cases v <;> rfl

theorem recoverForPorts_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => recoverForPorts k p.1 p.2)
      encRequest (encOption encNames) :=
  joinOffers_poly.comp (prod (firstOffering_poly k (false,true)) (firstOffering_poly k (true,false)))

set_option maxHeartbeats 1200000 in
theorem recoverByFlood_poly (k : Nat) :
    ComputableInPolyTime (recoverByFlood k) encCNF (encList encRegion) := by
  let request := fst encRequest encNames
  let region := request.snd'.prod (snd encRequest encNames)
  have emit := optionElimWithInput (body := fun (p : CNF Nat × Ends) ns => [(p.2,ns)])
    (recoverForPorts_poly k) (const ([] : List Region))
    (cons' region (const []))
  have block : ComputableInPolyTime (fun p : CNF Nat × Ends =>
      match recoverForPorts k p.1 p.2 with | none => [] | some ns => [(p.2,ns)])
      encRequest (encList encRegion) := by
    apply emit.of_enc_eq
    intro p
    cases recoverForPorts k p.1 p.2 <;> rfl
  exact flatMapWithInput (f := fun (f : CNF Nat) b =>
    match recoverForPorts k f b with | none => [] | some ns => [(b,ns)])
    (endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) block

theorem shrinkByFlood_poly (k : Nat) : ComputableInPolyTime (shrinkByFlood k) encCNF encCNF := by
  have head := (ComputableInPolyTime.head? encRegion).comp (recoverByFlood_poly k)
  have machine := optionElimWithInput (body := fun f q => reduceAt (k+k) f q.1 q.2)
    head id' (reduceAt_poly (k+k))
  apply machine.of_enc_eq
  intro f
  cases h : (recoverByFlood k f).head? <;> simp [shrinkByFlood,h]

end CanonicalResidual.TwoTerminal

namespace CanonicalResidual.NAE

open Cslib.Logic.PL TwoTerminal

theorem flood_recovers_wired_ports {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) {name : Nat → Nat} (inj : Function.Injective name) {input : CNF Nat}
    (observed : ∀ c, c ∈ input ↔ c ∈ (encodeRows (wiredRows g f)).relabel name) :
    ∃ inside, ((wireRegion g w name).1,inside) ∈ recoverByFlood (wireBudget g) input :=
  flood_recovery_complete (every_wire_recovers g hw inj observed)

theorem flood_fixed_of_no_leaf (edges : Hypergraph) (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (k+2))
    (noLeaf : ∀ e ∈ edges, ∀ v ∈ e, (edges.filter fun q => v ∈ q).card ≠ 1) :
    shrinkByFlood k (encode edges) = encode edges := by
  have none := flood_recovery_empty_of_no_layout (no_small_two_terminal_region edges k size expand noLeaf)
  simp [shrinkByFlood,none]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.TwoTerminal.flood_candidate_count
#print axioms CanonicalResidual.TwoTerminal.recoverByFlood_poly
#print axioms CanonicalResidual.TwoTerminal.shrinkByFlood_poly
#print axioms CanonicalResidual.NAE.flood_recovers_wired_ports
#print axioms CanonicalResidual.NAE.flood_fixed_of_no_leaf
