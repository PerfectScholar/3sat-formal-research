import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverTracks
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverSamplingNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev V := encList N
private abbrev S := encPair (encOption N) B
private abbrev Ss := encList S
private abbrev CC := encPair S S
private abbrev TC := encList CC
private abbrev F := encCNF
private abbrev A := encOption B

attribute [local irreducible] ComputableInPolyTime encList encPair encOption in
private theorem filtered {α β ι : Type} {EA : α ↪ List Bool} {EB : β ↪ List Bool} {I : ι ↪ List Bool}
    {xs : ι → List α} {test : ι × α → Option β}
    (list : ComputableInPolyTime xs I (encList EA))
    (operate : ComputableInPolyTime test (encPair I EA) (encOption EB)) :
    ComputableInPolyTime (fun i => (xs i).filterMap (fun a => test (i,a))) I (encList EB) := by
  let arg := encPair I EA
  let rule := optionElimWithInput (body := fun (_ : ι × α) b => [b]) operate (const [])
    (cons' (snd arg EB) (const []))
  have joined := flatMapWithInput (f := fun i a => (test (i,a)).elim [] (fun b => [b])) list rule
  exact joined.of_enc_eq (fun i => by
    apply congrArg (encList EB)
    generalize xs i = used
    induction used with
    | nil => rfl
    | cons a tail ih => cases h : test (i,a) <;> simp [h,ih])

theorem binaryUnpair_poly : ComputableInPolyTime Nat.unpair N K := by
  let s := binary_sqrt
  let encoded := binary_sub' (id' (encIn := N)) (binary_mul' s s)
  let branch := binary_lt' encoded s
  let routine := branch.ite (encoded.prod s) (s.prod (binary_sub' encoded s))
  exact routine.of_enc_eq (fun x => by
    change K (Nat.unpair x) = K
      (if decide (x-x.sqrt*x.sqrt < x.sqrt) = true then (x-x.sqrt*x.sqrt,x.sqrt)
        else (x.sqrt,x-x.sqrt*x.sqrt-x.sqrt))
    simp [Nat.unpair])

private theorem tag_poly : ComputableInPolyTime tag N N := binaryUnpair_poly.fst'
private theorem code_poly : ComputableInPolyTime code N N := binaryUnpair_poly.snd'
private theorem coordinates_poly : ComputableInPolyTime coordinates N K := binaryUnpair_poly.comp code_poly

private theorem node_poly : ComputableInPolyTime (fun p : Nat × Nat => node p.1 p.2) K N :=
  binary_pair' (const 2) (binary_pair' (fst N N) (snd N N))

private theorem chainAt_poly : ComputableInPolyTime chainAt K (encOption K) := by
  let endpoint := fst N N
  let p := coordinates_poly.comp endpoint
  let inside := beq (tag_poly.comp endpoint) (const 2)
  let next := node_poly.comp (p.fst'.prod (binary_add' p.snd' (const 1)))
  let yes := bool_and' inside (beq (snd N N) next)
  exact yes.ite ((optionSome K).comp p) (const none)

theorem chainPositions_poly : ComputableInPolyTime chainPositions Ks Ks :=
  filtered id' (chainAt_poly.comp (snd Ks K))

private theorem starts_poly : ComputableInPolyTime starts Ks V := by
  let p := snd Ks K
  have read : ComputableInPolyTime (fun a : List (Nat × Nat) × (Nat × Nat) =>
      if a.2.2 == 0 then some a.2.1 else none) (encPair Ks K) (encOption N) :=
    (beq p.snd' (const 0)).ite ((optionSome N).comp p.fst') (const none)
  exact filtered id' read

private theorem decodePort_poly : ComputableInPolyTime decodePort N (encOption S) := by
  let c := coordinates_poly
  let both := ((optionSome N).comp c.fst').prod (beq c.snd' (const 1))
  let fixed := (beq code_poly (const 1)).ite (const (some (none,false)))
    ((beq code_poly (const 2)).ite (const (some (none,true))) (const (encOut := encOption S) none))
  let rail := (beq tag_poly (const 1)).ite ((optionSome S).comp both) (const none)
  exact (beq tag_poly (const 0)).ite fixed rail

private abbrev Context := encPair Ks N

private theorem readSpoke_poly :
    ComputableInPolyTime (fun x : (List (Nat × Nat) × Nat) × (Nat × Nat) =>
      readSpoke x.1.1 x.1.2 x.2) (encPair Context K) (encOption S) := by
  let target := snd Context K
  let context := fst Context K
  let coord := coordinates_poly.comp target.fst'
  let localTag := beq (tag_poly.comp target.fst') (const 2)
  let sameRow := beq coord.fst' context.snd'
  let notFirst := bool_not.comp (beq coord.snd' (const 0))
  let present := contains context.fst' coord
  let yes := bool_and' (bool_and' (bool_and' localTag sameRow) notFirst) present
  exact yes.ite (decodePort_poly.comp target.snd') (const none)

private abbrev EdgesAndCoords := encPair Ks Ks
private abbrev Position := encPair EdgesAndCoords N

theorem readSignals_poly :
    ComputableInPolyTime (fun p : (List (Nat × Nat) × List (Nat × Nat)) × Nat =>
      readSignals p.1.1 p.1.2 p.2) Position Ss := by
  let p := fst Position K
  let args := (p.fst'.snd'.prod p.snd').prod (snd Position K)
  exact filtered (fst EdgesAndCoords N).fst' (readSpoke_poly.comp args)

private theorem rePair_poly : ComputableInPolyTime rePair Ss TC := by
  let ss := fst Ss U
  let i := unary_mul' (const 2) (snd Ss U)
  let first := listGetDWithInput ss i (none,false)
  let after := listGetDWithInput ss (unary_add' i (const 1)) (none,false)
  let amount := unary_range' (unary_div' (length_list S) (const 2))
  exact (mapWithInput (f := fun (ss : List Signal) i => (ss.getD (2*i) (none,false),ss.getD (2*i+1) (none,false)))
    amount (first.prod after)).of_enc_eq (fun _ => by simp [rePair])

theorem decodeBank_poly : ComputableInPolyTime decodeBank Ks encBank := by
  let ids := starts_poly.comp (snd Ks Ks)
  let blocks := mapWithInput
    (f := fun (p : List (Nat × Nat) × List (Nat × Nat)) i => rePair (readSignals p.1 p.2 i))
    ids (rePair_poly.comp readSignals_poly)
  exact blocks.comp ((id' (encIn := Ks)).prod chainPositions_poly)

theorem recover_poly : ComputableInPolyTime recover F encBank :=
  decodeBank_poly.comp recoverEdges_poly

theorem recognizable_poly : ComputableInPolyTime recognizable F B :=
  beq (rawBank_poly.comp recover_poly) id'

theorem attempt_poly : ComputableInPolyTime attempt F A :=
  checked_poly.comp (id'.prod recover_poly)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery
