import ResidualNAEQuadraticCliqueTripleProfile
import ResidualNAEQuadraticCliquePairBoundaryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep_poly)
open ComponentMinimum (Tagged groups_poly piece_poly)

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

abbrev encPorts := encPair encNat encKey
abbrev encState := encPair encBool encBool
abbrev encProfile := encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Bs := encList Ws
private abbrev R := encPair encPorts (encPair (encList N) (encList K))
private abbrev Ts := encList (encPair N W)
private abbrev M := encOption I
private abbrev E := encEnergy
private abbrev P := encPair U encPorts
private abbrev J := encPair encPorts encState
private abbrev TableRow := encPair N (encPair N B)

private theorem internal_poly : ComputableInPolyTime (fun x : Ports × Nat => internal x.1 x.2) (encPair encPorts N) B := by
  let p := fst encPorts N
  let x := snd encPorts N
  let a := bool_not.comp (beq x p.fst')
  let b := bool_not.comp (beq x p.snd'.fst')
  let c := bool_not.comp (beq x p.snd'.snd')
  exact bool_and' (bool_and' a b) c

attribute [local irreducible] internal in
private theorem outside_poly : ComputableInPolyTime (fun x : Ports × List Coupling => outside x.1 x.2) (encPair encPorts Ws) Ws := by
  let F := encPair encPorts Ws
  let p := (fst F W).fst'
  let r := (snd F W).fst'
  have first : ComputableInPolyTime (fun x : (Ports × List Coupling) × Coupling => internal x.1.1 x.2.1.1)
      (encPair F W) B := internal_poly.comp (p.prod r.fst')
  have last : ComputableInPolyTime (fun x : (Ports × List Coupling) × Coupling => internal x.1.1 x.2.1.2)
      (encPair F W) B := internal_poly.comp (p.prod r.snd')
  exact filterWithInput (test := fun (x : Ports × List Coupling) (r : Coupling) => internal x.1 r.1.1 && internal x.1 r.1.2)
    (snd encPorts Ws) (bool_and' first last)

attribute [local irreducible] outside in
private theorem routing_poly : ComputableInPolyTime (fun x : Ports × List Coupling => routing x.1 x.2) (encPair encPorts Ws) R := by
  let ys := snd encPorts Ws
  let stage := (fst encPorts Ws).prod ((live_poly.comp ys).prod ((map (fst K I)).comp ys))
  exact stage.comp ((fst encPorts Ws).prod outside_poly)

attribute [local irreducible] internal in
private theorem tag_poly : ComputableInPolyTime (fun x : Route × List Coupling => tag x.1 x.2) (encPair R Ws) Ts := by
  let F := encPair R Ws
  let q := (fst F W).fst'
  let r := snd F W
  let u := r.fst'.fst'
  let v := r.fst'.snd'
  let endpoint := (internal_poly.comp (q.fst'.prod u)).ite u v
  have root : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => owner x.1.1 x.2)
      (encPair F W) N := rep_poly.comp (q.snd'.prod endpoint)
  have entry : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => (owner x.1.1 x.2,x.2))
      (encPair F W) (encPair N W) := root.prod r
  exact mapWithInput (f := fun (x : Route × List Coupling) (r : Coupling) => (owner x.1 r,r)) (snd R Ws) entry

attribute [local irreducible] routing tag in
theorem pieces_poly : ComputableInPolyTime (fun x : Ports × List Coupling => pieces x.1 x.2) (encPair encPorts Ws) Bs := by
  have emit := mapWithInput (f := fun (ts : Tagged) k => ComponentMinimum.piece ts k) groups_poly piece_poly
  exact emit.comp (tag_poly.comp (routing_poly.prod (snd encPorts Ws)))

private theorem conditioned_poly : ComputableInPolyTime (fun x : (Ports × State) × List Coupling =>
    conditioned x.1.1 x.1.2 x.2) (encPair J Ws) E := by
  let x := fst J Ws
  let p := x.fst'
  let s := x.snd'
  let a := (p.snd'.fst').prod (p.fst'.prod s.fst')
  let b := (p.snd'.snd').prod (p.fst'.prod s.snd')
  let ps := cons' a (cons' b (const (encOut := encList TableRow) []))
  exact Budget.transport_poly.comp (ps.prod ((const 0).prod (snd J Ws)))

attribute [local irreducible] conditioned Articulation.minimum in
private theorem local_cost_poly : ComputableInPolyTime (fun x : (Nat × Ports) × State × List Coupling =>
    localCost x.1.1 x.1.2 x.2.1 x.2.2) (encPair P (encPair encState Ws)) M := by
  let q := fst P (encPair encState Ws)
  let x := snd P (encPair encState Ws)
  let merged := conditioned_poly.comp ((q.snd'.prod x.fst').prod x.snd')
  have bound : ComputableInPolyTime (fun x : Nat × Energy => Articulation.minimum x.1 x.2.2)
      (encPair U E) M := Articulation.minimum_poly.comp ((fst U E).prod (snd U E).snd')
  have adjusted := optionMapWithInput (f := fun (x : Nat × Energy) (v : Int) => v - x.2.1) bound
    (intBin_sub' (snd (encPair U E) I) (fst (encPair U E) I).snd'.fst')
  exact adjusted.comp (q.fst'.prod merged)

theorem pair_options_poly {A X Y : Type} {enc : A ↪ List Bool} {ea : X ↪ List Bool} {eb : Y ↪ List Bool}
    {f : A → Option X} {g : A → Option Y}
    (fa : ComputableInPolyTime f enc (encOption ea)) (gb : ComputableInPolyTime g enc (encOption eb)) :
    ComputableInPolyTime (fun x => pairOptions (f x) (g x)) enc (encOption (encPair ea eb)) := by
  let pair := (fst (encPair enc ea) eb).snd'.prod (snd (encPair enc ea) eb)
  let rhs := optionMapWithInput (f := fun (p : A × X) b => (p.2,b)) (gb.comp (fst enc ea)) pair
  have h := optionElimWithInput (body := fun (a : A) (b : X) => (g a).map (b,·)) fa (const none) rhs
  exact h.of_enc_eq (fun a => by cases f a <;> rfl)

attribute [local irreducible] pairOptions localCost in
theorem profile_poly : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => profile x.1.1 x.1.2 x.2)
    (encPair P Ws) (encOption encProfile) := by
  have query (s : State) : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => localCost x.1.1 x.1.2 s x.2)
      (encPair P Ws) M := local_cost_poly.comp ((fst P Ws).prod ((const s).prod (snd P Ws)))
  exact pair_options_poly (query (false,false)) (pair_options_poly (query (false,true))
    (pair_options_poly (query (true,false)) (query (true,true))))

#print axioms pieces_poly
#print axioms profile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
