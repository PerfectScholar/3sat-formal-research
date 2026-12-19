
import ResidualChainMatchingModel
import ResidualChainMatchingNative

namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev V := encPair U BatchBinary.encLit
private abbrev Vs := encList V
private abbrev Rs := encList Vs
private abbrev P := encPair Rs Vs
private abbrev E := encPair U U
private abbrev Es := encList E
private abbrev J := encPair P Es

theorem mates_poly : ComputableInPolyTime mates P Es := by
  have dimension' : ComputableInPolyTime dimension P U :=
    unary_add' ((length_list Vs).comp (fst Rs Vs)) ((length_list V).comp (snd Rs Vs))
  exact (BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp
    (word_poly.prod dimension')).of_enc_eq (fun _ => rfl)

private theorem choiceAt_poly : ComputableInPolyTime
    (fun p : (Lists × List Choice) × List (Nat × Nat) × Nat => choiceAt p.1 p.2.1 p.2.2)
    (encPair P (encPair Es U)) V := by
  let F := encPair P (encPair Es U)
  let input := fst P (encPair Es U)
  let sndInput := snd P (encPair Es U)
  let x := fst F E
  let e := snd F E
  let found := findWithInput
    (test := fun (p : (Lists × List Choice) × List (Nat × Nat) × Nat) e => e.1 == p.2.2)
    sndInput.fst' (beq e.fst' x.snd'.snd')
  let pos := (optionGetDWithInput found (sndInput.snd'.prod (const (encOut := U) 0))).snd'
  exact (listGetDWithInput input.snd' pos ((0,0,false) : Choice)).of_enc_eq (fun _ => rfl)

theorem representatives_poly : ComputableInPolyTime representatives Rs Vs := by
  have cols : ComputableInPolyTime palette Rs Vs := (AutarkyProfile.dedup_poly V).comp (flatten V)
  have make : ComputableInPolyTime (fun p : Lists × List Choice => (p,mates p)) P J :=
    id'.prod mates_poly
  let x := fst J U
  let i := snd J U
  have found := mapWithInput (f := fun (p : (Lists × List Choice) × List (Nat × Nat)) i =>
    choiceAt p.1 p.2 i)
    (unary_range' ((length_list Vs).comp (fst P Es).fst'))
    (choiceAt_poly.comp (x.fst'.prod (x.snd'.prod i)))
  exact (found.comp (make.comp (id'.prod cols))).of_enc_eq (fun _ => rfl)

#print axioms representatives_poly

end CanonicalResidual.SemanticSupport.ChoiceMatching

namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ChoiceMatching (Choice representatives_poly)

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev E := encPair N (encPair N N)
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev V := encPair U BatchBinary.encLit
private abbrev Vs := encList V
private abbrev T := encPair Ns V
private abbrev Ds := encList Ns
private abbrev P := encPair Es (encPair Ns U)
private abbrev J := encPair Es (encPair Ds Vs)

theorem owner_poly : ComputableInPolyTime (fun p : List Edge × Nat => owner p.1 p.2)
    (encPair Es N) (encOption N) := by
  let x := fst (encPair Es N) E
  let e := snd (encPair Es N) E
  have found := findWithInput (test := fun (p : List Edge × Nat) e => e.2.1 == p.2)
    (fst Es N) (beq e.snd'.fst' x.snd')
  exact (optionMapWithInput (f := fun (_ : List Edge × Nat) e => e.1)
    found (snd (encPair Es N) E).fst').of_enc_eq (fun _ => rfl)

theorem chosenNames_poly : ComputableInPolyTime
    (fun p : List Edge × List Nat × Nat => chosenNames p.1 p.2.1 p.2.2) P Ns := by
  let es := fst Es (encPair Ns U)
  let args := snd Es (encPair Ns U)
  let item := listGetDWithInput args.fst' args.snd' 0
  let rest := listDropWithInput args.fst' args.snd'
  let x := fst P N
  let n := snd P N
  have tail := CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (p : List Edge × List Nat × Nat) v => owner p.1 v)
    rest (owner_poly.comp (x.fst'.prod n))
  exact (cons' item tail).of_enc_eq (fun _ => rfl)

theorem liftChoices_poly : ComputableInPolyTime
    (fun p : List Edge × Demands × List Choice => liftChoices p.1 p.2.1 p.2.2) J Ns := by
  let x := fst J T
  let p := snd J T
  let paired := (ComputableInPolyTime.zip Ns V).comp (snd Es (encPair Ds Vs))
  have attempt := flatMapWithInput (f := fun (p : List Edge × Demands × List Choice) (item : List Nat × Choice) =>
    chosenNames p.1 item.1 item.2.1)
    paired (chosenNames_poly.comp (x.fst'.prod (p.fst'.prod p.snd'.fst')))
  exact attempt.of_enc_eq (fun _ => rfl)

theorem candidate_poly : ComputableInPolyTime candidate C Ns := by
  have compile : ComputableInPolyTime
      (fun f : CNF Nat => ((network f).1,demands f)) C (encPair Es Ds) :=
    network_poly.fst'.prod demands_poly
  let ds := snd Es Ds
  have packed := (fst Es Ds).prod (ds.prod ((representatives_poly.comp allocation_poly).comp ds))
  exact (liftChoices_poly.comp (packed.comp compile)).of_enc_eq (fun _ => rfl)

#print axioms candidate_poly

end CanonicalResidual.ChainMatching
