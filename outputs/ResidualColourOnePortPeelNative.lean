import ResidualColourOnePortPeelRun
import ResidualColourTwoPortDiscoveryNative

namespace CanonicalResidual.ColourApexFold.OnePortPeel

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoPortProjection (exterior)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev O := encOption N
private abbrev B := encBool
private abbrev Q := encPair H O
private abbrev HF := encPair H H
private abbrev HR := encPair H V

set_option maxHeartbeats 560000

private theorem available_poly : ComputableInPolyTime (fun p : Graph × Option Nat => available p.1 p.2) Q V := by
  let p := fst Q N
  let x := (optionSome N).comp (snd Q N)
  exact filterWithInput (test := fun (p : Graph × Option Nat) v => p.2 != some v)
    ((AutarkyProfile.dedup_poly N).comp (fst H O).fst') (bool_not.comp (beq p.snd' x))

private theorem frame_poly : ComputableInPolyTime (fun p : Graph × Option Nat => frame p.1 p.2) Q H :=
  induce_poly.comp ((fst H O).prod available_poly)

theorem check_poly : ComputableInPolyTime (fun p : Graph × List Nat => check p.1 p.2) HR B :=
  TwoSAT.computableInPolyTime_solve.comp (two_cnf_poly.comp induce_poly)

attribute [local irreducible] check TwoPortProjection.Discovery.component in
private theorem atSeed_poly : ComputableInPolyTime (fun p : (Graph × Graph) × Nat => atSeed p.1.1 p.1.2 p.2)
    (encPair HF N) (encOption V) := by
  let p := fst HF N
  let seed := snd HF N
  let r := TwoPortProjection.Discovery.component_poly.comp (p.snd'.prod seed)
  let packet : ComputableInPolyTime
      (fun p : (Graph × Graph) × Nat => (p.1.1,TwoPortProjection.Discovery.component (p.1.2,p.2)))
      (encPair HF N) HR := p.fst'.prod r
  let on := (optionSome V).comp (snd H V)
  let tested : ComputableInPolyTime (fun q : Graph × List Nat => if check q.1 q.2 then some q.2 else none)
      HR (encOption V) := check_poly.ite on (const (encOut := encOption V) none)
  apply (tested.comp packet).of_enc_eq
  intro p
  simp only [atSeed,Function.comp_apply]

attribute [local irreducible] atSeed in
private theorem scan_frame_poly : ComputableInPolyTime
    (fun p : Graph × Graph => p.2.1.findSome? (atSeed p.1 p.2)) HF (encOption V) := by
  exact findSome_poly (offer := fun (p : Graph × Graph) (s : Nat) => atSeed p.1 p.2 s)
    (snd H H).fst' atSeed_poly

attribute [local irreducible] atSeed frame in
private theorem atPort_poly : ComputableInPolyTime (fun p : Graph × Option Nat => atPort p.1 p.2) Q (encOption V) :=
  scan_frame_poly.comp ((fst H O).prod frame_poly)

private theorem ports_poly : ComputableInPolyTime (fun g : Graph => none::g.1.dedup.map some) H (encList O) :=
  cons' (const (encOut := O) none) ((map (optionSome N)).comp ((AutarkyProfile.dedup_poly N).comp (fst V Es)))

attribute [local irreducible] atPort in
theorem locate_poly : ComputableInPolyTime locate H (encOption V) := by
  change ComputableInPolyTime (fun g : Graph => (none::g.1.dedup.map some).findSome? (atPort g)) H (encOption V)
  exact findSome_poly (offer := fun (g : Graph) (p : Option Nat) => atPort g p) ports_poly atPort_poly

private theorem exterior_poly : ComputableInPolyTime (fun p : Graph × List Nat => exterior p.1 p.2) HR H := by
  let p := fst HR N
  let x := snd HR N
  let keeps := bool_not.comp (contains p.snd' x)
  have kept := filterWithInput (test := fun (p : Graph × List Nat) x => !p.2.contains x) (fst H V).fst' keeps
  exact induce_poly.comp ((fst H V).prod kept)

attribute [local irreducible] locate exterior in
theorem step_poly : ComputableInPolyTime step H H := by
  exact (optionElimWithInput (body := exterior) locate_poly (id' (encIn := H)) exterior_poly).of_enc_eq
    (fun g => by cases h : locate g <;> simp [step,h])

private theorem within_size {source residual : Graph} (h : Within source residual) :
    (H residual).length ≤ (H source).length := by
  have a := length_encList_sublist N h.1
  have b := length_encList_sublist E h.2
  change (V residual.1).length ≤ (V source.1).length at a
  change (Es residual.2).length ≤ (Es source.2).length at b
  simp only [length_encPair]
  omega

theorem run_poly : ComputableInPolyTime run H H := by
  let counter : ComputableInPolyTime fuel H U :=
    unary_add' ((length_list N).comp (fst V Es)) (const (encOut := U) 1)
  let tick : ComputableInPolyTime (fun p : Graph × Graph => step p.2) (encPair H H) H :=
    step_poly.comp (snd H H)
  exact (iterateWith_spec (step := fun _ st => step st) (id' (encIn := H)) counter (id' (encIn := H)) tick
    (fun g _ s => Within g s) (fun g => ⟨List.Sublist.refl _,List.Sublist.refl _⟩)
    (fun _ _ s _ h => ⟨(step_within s).1.trans h.1,(step_within s).2.trans h.2⟩)
    (size := fun g => (H g).length) (id' (encIn := H)).polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

end CanonicalResidual.ColourApexFold.OnePortPeel
