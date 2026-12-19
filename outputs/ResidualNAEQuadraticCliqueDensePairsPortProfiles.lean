import ResidualNAEQuadraticCliqueDensePairsPortBlock

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover

set_option maxHeartbeats 4800000

def pairPorts (p : Key) : List Nat := [p.1,p.2]

def triplePorts (p : TripleBoundary.Ports) : List Nat := [p.1,p.2.1,p.2.2]

private theorem pair_internal (p : Key) (v : Nat) :
    PairBoundary.internal p v = !(pairPorts p).contains v := by
  apply Bool.eq_iff_iff.mpr
  rw [PairBoundary.internal_spec]
  simp [pairPorts]

private theorem triple_internal (p : TripleBoundary.Ports) (v : Nat) :
    TripleBoundary.internal p v = !(triplePorts p).contains v := by
  apply Bool.eq_iff_iff.mpr
  simp [TripleBoundary.internal,triplePorts,and_assoc]

private theorem owner_choice (b : Bool) (u v : Nat) :
    (if !b then u else v) = (if b then v else u) := by cases b <;> rfl

theorem pair_pieces_ports (p : Key) (xs : List Coupling) :
    PairBoundary.pieces p xs = PortPartition.pieces (pairPorts p) xs := by
  have outside : PairBoundary.outside p xs = PortPartition.outside (pairPorts p) xs := by
    simp only [PairBoundary.outside,PortPartition.outside,pair_internal]
  have tag : PairBoundary.tag (PairBoundary.routing p xs) xs =
      PortPartition.tag (PortPartition.routing (pairPorts p) xs) xs := by
    simp only [PairBoundary.tag,PortPartition.tag,PairBoundary.owner,PortPartition.owner,
      PairBoundary.zone,PortPartition.zone,PairBoundary.routing,PortPartition.routing]
    simp only [outside,pair_internal,owner_choice]
    rfl
  simp only [PairBoundary.pieces,PortPartition.pieces,tag]

theorem triple_pieces_ports (p : TripleBoundary.Ports) (xs : List Coupling) :
    TripleBoundary.pieces p xs = PortPartition.pieces (triplePorts p) xs := by
  have outside : TripleBoundary.outside p xs = PortPartition.outside (triplePorts p) xs := by
    simp only [TripleBoundary.outside,PortPartition.outside,triple_internal]
  have tag : TripleBoundary.tag (TripleBoundary.routing p xs) xs =
      PortPartition.tag (PortPartition.routing (triplePorts p) xs) xs := by
    simp only [TripleBoundary.tag,PortPartition.tag,TripleBoundary.owner,PortPartition.owner,
      TripleBoundary.zone,PortPartition.zone,TripleBoundary.routing,PortPartition.routing]
    simp only [outside,triple_internal,owner_choice]
    rfl
  simp only [TripleBoundary.pieces,PortPartition.pieces,tag]

theorem port_piece_sublist {ports : List Nat} {xs b : List Coupling} (seen : b ∈ PortPartition.pieces ports xs) :
    b.Sublist xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  have h := (List.filter_sublist (l := PortPartition.tag (PortPartition.routing ports xs) xs)
    (p := fun r => r.1 == k)).map Prod.snd
  simpa only [ComponentMinimum.piece,PortPartition.tag,List.map_map,Function.comp_def,List.map_id'] using h

theorem port_piece_canonical {ports : List Nat} {xs b : List Coupling} (canon : Fixed.Canonical xs)
    (seen : b ∈ PortPartition.pieces ports xs) : Fixed.Canonical b :=
  let sub := port_piece_sublist seen
  ⟨canon.1.sublist (sub.map Prod.fst),fun r seen => canon.2 r (sub.subset seen)⟩

private theorem pair_confined (p : Key) (s : Bool) :
    Confined (pairPorts p) (PairBoundary.identification p s) := by
  intro r hr
  simp only [PairBoundary.identification,List.mem_singleton] at hr
  subst r
  simp [pairPorts]

private theorem triple_confined (p : TripleBoundary.Ports) (s : TripleBoundary.State) :
    Confined (triplePorts p) (TripleBoundary.identification p s) := by
  intro r hr
  simp only [TripleBoundary.identification,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp [triplePorts]

private theorem four_confined (p : FourBoundary.Ports) (s : FourBoundary.State) :
    Confined (FourBoundary.portNames p) (FourBoundary.identification p s) := by
  intro r hr
  simp only [FourBoundary.identification,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [FourBoundary.portNames]

private theorem five_ports (p : FiveBoundary.Names) :
    FiveBoundary.portNames p = FourBoundary.portNames p.1 ++ [p.2] := by
  rfl

private theorem five_confined (p : FiveBoundary.Names) (s : Bool) :
    Confined (FiveBoundary.portNames p) (FiveBoundary.identification p s) := by
  intro r hr
  simp only [FiveBoundary.identification,List.mem_singleton] at hr
  subst r
  simp [five_ports,FourBoundary.portNames]

theorem PortObstruction.pair_cost_refuses {es : List Coupling} (shape : PortObstruction es)
    {p : Key} {xs : List Coupling} (canon : Fixed.Canonical xs)
    (covers : ContainsExterior es (pairPorts p) xs) (clauses : Nat) (s : Bool) :
    PairBoundary.localCost clauses p s xs = none := by
  have no := shape.conditioned_minimum_refuses (by change 2 ≤ 5; decide : (pairPorts p).length ≤ 5)
    (pair_confined p s) canon covers clauses 0
  simp [PairBoundary.localCost,PairBoundary.conditioned,no]

theorem PortObstruction.triple_profile_refuses {es : List Coupling} (shape : PortObstruction es)
    {p : TripleBoundary.Ports} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : ContainsExterior es (triplePorts p) xs) (clauses : Nat) :
    TripleBoundary.profile clauses p xs = none := by
  have no (s : TripleBoundary.State) := shape.conditioned_minimum_refuses
    (by change 3 ≤ 5; decide : (triplePorts p).length ≤ 5) (triple_confined p s) canon covers clauses 0
  simp [TripleBoundary.profile,TripleBoundary.localCost,TripleBoundary.conditioned,TripleBoundary.pairOptions,no]

private theorem four_cost_refuses {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} (width : ports.length ≤ 5)
    {p : FourBoundary.Ports} (subPorts : FourBoundary.portNames p ⊆ ports) {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : ContainsExterior es ports xs) (clauses : Nat) (s : FourBoundary.State) :
    FourBoundary.localCost clauses p s xs = none := by
  have confined : Confined ports (FourBoundary.identification p s) := fun r seen =>
    ⟨subPorts (four_confined p s r seen).1,subPorts (four_confined p s r seen).2⟩
  have no := shape.conditioned_minimum_refuses width confined canon covers clauses 0
  simp [FourBoundary.localCost,FourBoundary.conditioned,no]

private theorem four_profile_wide {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} (width : ports.length ≤ 5)
    {p : FourBoundary.Ports} (subPorts : FourBoundary.portNames p ⊆ ports) {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : ContainsExterior es ports xs) (clauses : Nat) :
    FourBoundary.profile clauses p xs = none := by
  simp [FourBoundary.profile,FourBoundary.slice,TripleBoundary.pairOptions,
    four_cost_refuses shape width subPorts canon covers clauses]

theorem PortObstruction.four_profile_refuses {es : List Coupling} (shape : PortObstruction es)
    {p : FourBoundary.Ports} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : ContainsExterior es (FourBoundary.portNames p) xs) (clauses : Nat) :
    FourBoundary.profile clauses p xs = none :=
  four_profile_wide shape (by change 4 ≤ 5; decide) (fun _ h => h) canon covers clauses

theorem PortObstruction.five_profile_refuses {es : List Coupling} (shape : PortObstruction es)
    {p : FiveBoundary.Names} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : ContainsExterior es (FiveBoundary.portNames p) xs) (clauses : Nat) :
    FiveBoundary.profile clauses p xs = none := by
  have wide : (FiveBoundary.portNames p).length ≤ 5 := by rw [five_ports]; change 5 ≤ 5; decide
  have subPorts : FourBoundary.portNames p.1 ⊆ FiveBoundary.portNames p := by
    rw [five_ports]
    exact fun _ h => List.mem_append_left _ h
  have refuse (b : Bool) : FiveBoundary.readSlice clauses p b xs = none := by
    let c := FiveBoundary.condition p b xs
    have keeps : ContainsExterior es (FiveBoundary.portNames p) c.2 := transport_contains_exterior (five_confined p b) canon covers 0
    have no : FourBoundary.profile clauses p.1 c.2 = none :=
      four_profile_wide shape wide subPorts (Fixed.transport_canonical _ _) keeps clauses
    change (FourBoundary.profile clauses p.1 c.2).map (fun m => FiveBoundary.shift m (-c.1)) = none
    simp [no]
  simp [FiveBoundary.profile,TripleBoundary.pairOptions,refuse]

theorem pair_cost_refuses {e : Energy} {p : Key} {xs : List Coupling} (canon : Fixed.Canonical xs)
    (covers : Carries e (pairPorts p) xs) (clauses : Nat) (s : Bool) :
    PairBoundary.localCost clauses p s xs = none :=
  (pad_port_obstruction e).pair_cost_refuses canon covers clauses s

theorem triple_profile_refuses {e : Energy} {p : TripleBoundary.Ports} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : Carries e (triplePorts p) xs) (clauses : Nat) :
    TripleBoundary.profile clauses p xs = none :=
  (pad_port_obstruction e).triple_profile_refuses canon covers clauses

theorem four_profile_refuses {e : Energy} {p : FourBoundary.Ports} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : Carries e (FourBoundary.portNames p) xs) (clauses : Nat) :
    FourBoundary.profile clauses p xs = none :=
  (pad_port_obstruction e).four_profile_refuses canon covers clauses

theorem five_profile_refuses {e : Energy} {p : FiveBoundary.Names} {xs : List Coupling}
    (canon : Fixed.Canonical xs) (covers : Carries e (FiveBoundary.portNames p) xs) (clauses : Nat) :
    FiveBoundary.profile clauses p xs = none :=
  (pad_port_obstruction e).five_profile_refuses canon covers clauses

#print axioms pair_pieces_ports
#print axioms triple_pieces_ports
#print axioms PortObstruction.pair_cost_refuses
#print axioms PortObstruction.five_profile_refuses
#print axioms pair_cost_refuses
#print axioms triple_profile_refuses
#print axioms four_profile_refuses
#print axioms five_profile_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
