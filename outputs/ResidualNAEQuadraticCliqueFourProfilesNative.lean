import ResidualNAEQuadraticCliqueFourProfiles
import ResidualNAEQuadraticCliqueTripleBoundaryNative
import ResidualNAEQuadraticQuarticNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PortPartition

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep_poly)
open ComponentMinimum (Tagged groups_poly piece_poly)

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ns := encList N
private abbrev Ks := encList K
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Bs := encList Ws
private abbrev R := encPair Ns (encPair Ns Ks)
private abbrev Ts := encList (encPair N W)

private theorem outside_poly : ComputableInPolyTime (fun x : List Nat × List Coupling => outside x.1 x.2) (encPair Ns Ws) Ws := by
  let F := encPair Ns Ws
  let p := (fst F W).fst'
  let r := (snd F W).fst'
  have first : ComputableInPolyTime (fun x : (List Nat × List Coupling) × Coupling => !(x.1.1.contains x.2.1.1))
      (encPair F W) B := bool_not.comp (contains p r.fst')
  have last : ComputableInPolyTime (fun x : (List Nat × List Coupling) × Coupling => !(x.1.1.contains x.2.1.2))
      (encPair F W) B := bool_not.comp (contains p r.snd')
  exact filterWithInput (test := fun (x : List Nat × List Coupling) (r : Coupling) =>
    !(x.1.contains r.1.1) && !(x.1.contains r.1.2)) (snd Ns Ws) (bool_and' first last)

attribute [local irreducible] outside in
private theorem routing_poly : ComputableInPolyTime (fun x : List Nat × List Coupling => routing x.1 x.2) (encPair Ns Ws) R := by
  let rows := snd Ns Ws
  let stage := (fst Ns Ws).prod ((live_poly.comp rows).prod ((map (fst K I)).comp rows))
  exact stage.comp ((fst Ns Ws).prod outside_poly)

private theorem tag_poly : ComputableInPolyTime (fun x : Route × List Coupling => tag x.1 x.2) (encPair R Ws) Ts := by
  let F := encPair R Ws
  let q := (fst F W).fst'
  let r := snd F W
  let u := r.fst'.fst'
  let v := r.fst'.snd'
  let endpoint := (contains q.fst' u).ite v u
  have root : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => owner x.1.1 x.2)
      (encPair F W) N := rep_poly.comp (q.snd'.prod endpoint)
  have entry : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => (owner x.1.1 x.2,x.2))
      (encPair F W) (encPair N W) := root.prod r
  exact mapWithInput (f := fun (x : Route × List Coupling) (r : Coupling) => (owner x.1 r,r)) (snd R Ws) entry

attribute [local irreducible] routing tag in
theorem pieces_poly : ComputableInPolyTime (fun x : List Nat × List Coupling => pieces x.1 x.2) (encPair Ns Ws) Bs := by
  have emit := mapWithInput (f := fun (ts : Tagged) k => ComponentMinimum.piece ts k) groups_poly piece_poly
  exact emit.comp (tag_poly.comp (routing_poly.prod (snd Ns Ws)))

#print axioms pieces_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PortPartition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

abbrev encPorts := encPair encNat TripleBoundary.encPorts
abbrev encProfile := encPair TripleBoundary.encProfile TripleBoundary.encProfile

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Bs := encList Ws
private abbrev M := encOption I
private abbrev E := encEnergy
private abbrev P := encPair U encPorts
private abbrev J := encPair encPorts encFace
private abbrev TableRow := encPair N (encPair N B)

private theorem port_names_poly : ComputableInPolyTime portNames encPorts Ns := by
  let p := id' (encIn := encPorts)
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd'.fst' (cons' p.snd'.snd'.snd' (const []))))

attribute [local irreducible] portNames PortPartition.pieces in
theorem pieces_poly : ComputableInPolyTime (fun x : Ports × List Coupling => pieces x.1 x.2) (encPair encPorts Ws) Bs :=
  PortPartition.pieces_poly.comp ((port_names_poly.comp (fst encPorts Ws)).prod (snd encPorts Ws))

private theorem conditioned_poly : ComputableInPolyTime (fun x : (Ports × State) × List Coupling =>
    conditioned x.1.1 x.1.2 x.2) (encPair J Ws) E := by
  let x := fst J Ws
  let p := x.fst'
  let s := x.snd'
  let y := p.snd'.fst'.prod (p.fst'.prod (bool_not.comp s.fst'))
  let z := p.snd'.snd'.fst'.prod (p.fst'.prod (bool_not.comp s.snd'.fst'))
  let w := p.snd'.snd'.snd'.prod (p.fst'.prod (bool_not.comp s.snd'.snd'))
  let ps := cons' y (cons' z (cons' w (const (encOut := encList TableRow) [])))
  exact Budget.transport_poly.comp (ps.prod ((const 0).prod (snd J Ws)))

attribute [local irreducible] conditioned Articulation.minimum in
private theorem local_cost_poly : ComputableInPolyTime (fun x : (Nat × Ports) × State × List Coupling =>
    localCost x.1.1 x.1.2 x.2.1 x.2.2) (encPair P (encPair encFace Ws)) M := by
  let q := fst P (encPair encFace Ws)
  let x := snd P (encPair encFace Ws)
  let merged := conditioned_poly.comp ((q.snd'.prod x.fst').prod x.snd')
  have bound : ComputableInPolyTime (fun x : Nat × Energy => Articulation.minimum x.1 x.2.2)
      (encPair U E) M := Articulation.minimum_poly.comp ((fst U E).prod (snd U E).snd')
  have adjusted := optionMapWithInput (f := fun (x : Nat × Energy) (v : Int) => v - x.2.1) bound
    (intBin_sub' (snd (encPair U E) I) (fst (encPair U E) I).snd'.fst')
  exact adjusted.comp (q.fst'.prod merged)

attribute [local irreducible] TripleBoundary.pairOptions localCost in
private theorem slice_poly (b : Bool) : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => slice x.1.1 x.1.2 b x.2)
    (encPair P Ws) (encOption TripleBoundary.encProfile) := by
  have query (s : State) : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => localCost x.1.1 x.1.2 s x.2)
      (encPair P Ws) M := local_cost_poly.comp ((fst P Ws).prod ((const s).prod (snd P Ws)))
  exact TripleBoundary.pair_options_poly (query (b,false,false)) (TripleBoundary.pair_options_poly (query (b,false,true))
    (TripleBoundary.pair_options_poly (query (b,true,false)) (query (b,true,true))))

attribute [local irreducible] TripleBoundary.pairOptions slice in
theorem profile_poly : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => profile x.1.1 x.1.2 x.2)
    (encPair P Ws) (encOption encProfile) := TripleBoundary.pair_options_poly (slice_poly false) (slice_poly true)

#print axioms pieces_poly
#print axioms profile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
