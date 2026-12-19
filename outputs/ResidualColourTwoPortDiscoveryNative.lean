import ResidualColourTwoPortDiscoveryRun
import ResidualColourTwoPortBoundedNative

namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev P := encPair H E
private abbrev R := encPair E V
private abbrev S := encOption H
private abbrev Search := encPair N H

set_option maxHeartbeats 420000

private theorem available_poly : ComputableInPolyTime available P V := by
  let p := fst P N
  let x := snd P N
  let left := bool_not.comp (beq x p.snd'.fst')
  let right := bool_not.comp (beq x p.snd'.snd')
  exact filterWithInput (test := fun (p : Cut) v => v != p.2.1 && v != p.2.2)
    ((AutarkyProfile.dedup_poly N).comp (fst H E).fst') (bool_and' left right)

theorem frame_poly : ComputableInPolyTime frame P H :=
  induce_poly.comp ((fst H E).prod available_poly)

theorem component_poly : ComputableInPolyTime component (encPair H N) V := by
  let p := fst (encPair H N) N
  let v := snd (encPair H N) N
  have connected := Merge.connected_poly.comp (p.fst'.snd'.prod (p.snd'.prod v))
  exact filterWithInput (test := fun (p : Graph × Nat) v => Merge.connected p.1.2 p.2 v)
    (fst H N).fst' connected

private theorem smallComponent_poly : ComputableInPolyTime
    (fun p : (Nat × Graph) × Nat => smallComponent p.1.1 (p.1.2,p.2)) (encPair Search N) (encOption V) := by
  let q := fst Search N
  let r := component_poly.comp (q.snd'.prod (snd Search N))
  let piece := snd N V
  let small := binary_le' (length_list_binary' piece) (fst N V)
  let out := small.ite ((optionSome V).comp piece) (const (encOut := encOption V) none)
  exact (out.comp (q.fst'.prod r)).of_enc_eq (fun p => by
    by_cases h : (component (p.1.2,p.2)).length ≤ p.1.1 <;> simp [smallComponent,h])

attribute [local irreducible] smallComponent component in
private theorem chooseComponent_poly : ComputableInPolyTime
    (fun p : Nat × Graph => chooseComponent p.1 p.2) Search (encOption V) := by
  change ComputableInPolyTime
    (fun p : Nat × Graph => p.2.1.findSome? fun s => smallComponent p.1 (p.2,s)) Search (encOption V)
  exact findSome_poly (offer := fun (p : Nat × Graph) (s : Nat) => smallComponent p.1 (p.2,s))
    (snd N H).fst' smallComponent_poly

attribute [local irreducible] chooseComponent frame in
private theorem offer_poly : ComputableInPolyTime (fun p : (Nat × Graph) × Edge => offer p.1.1 (p.1.2,p.2))
    (encPair Search E) (encOption R) := by
  let atPair := encPair Search E
  let q := fst Search E
  let e := snd Search E
  let selected := chooseComponent_poly.comp (q.fst'.prod (frame_poly.comp (q.snd'.prod e)))
  exact optionMapWithInput (f := fun (p : (Nat × Graph) × Edge) r => (p.2,r)) selected
    ((fst atPair V).snd'.prod (snd atPair V))

theorem pairs_poly : ComputableInPolyTime pairs H Es := by
  let e := snd H E
  exact filterWithInput (test := fun (_ : Graph) (e : Edge) => e.1 != e.2)
    (PairQuotient.pool_poly.comp ((AutarkyProfile.dedup_poly N).comp (fst V Es)))
    (bool_not.comp (beq e.fst' e.snd'))

attribute [local irreducible] offer pairs in
theorem locate_uniform_poly : ComputableInPolyTime (fun p : Nat × Graph => locate p.1 p.2) Search (encOption R) := by
  change ComputableInPolyTime
    (fun p : Nat × Graph => (pairs p.2).findSome? fun e => offer p.1 (p.2,e)) Search (encOption R)
  let pool : ComputableInPolyTime (fun p : Nat × Graph => pairs p.2) Search Es := pairs_poly.comp (snd N H)
  exact findSome_poly (offer := fun (p : Nat × Graph) (e : Edge) => offer p.1 (p.2,e)) pool offer_poly

attribute [local irreducible] locate in
theorem locate_poly (cap : Nat) : ComputableInPolyTime (locate cap) H (encOption R) := by
  let payload : ComputableInPolyTime (fun g : Graph => (cap,g)) H Search :=
    (const (encIn := H) (encOut := N) cap).prod (id' (encIn := H))
  exact locate_uniform_poly.comp payload

attribute [local irreducible] locate project in
theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) H S := by
  let keep := optionSome H
  let projected := project_poly cap
  let atRegion := optionGetDWithInput projected (keep.comp (fst H R))
  exact (optionElimWithInput (body := fun (g : Graph) r => (project cap (g,r)).getD (some g))
    (locate_poly cap) keep atRegion).of_enc_eq (fun g => by cases h : locate cap g <;> simp [step,h])

private theorem advance_poly (cap : Nat) : ComputableInPolyTime (advance cap) S S := by
  have res := optionMapWithInput (f := fun (_ : Option Graph) g => step cap g) (id' (encIn := S))
    ((step_poly cap).comp (snd S H))
  exact (optionGetDWithInput res (const (encOut := S) none)).of_enc_eq
    (fun p => by cases p <;> rfl)

private theorem within_size {original : Graph} {s : Option Graph} (inside : PairQuotient.Within original s) :
    (S s).length ≤ (S (some (original.1,PairQuotient.pool original.1))).length := by
  cases s with
  | none => simp [encOption_none,encOption_some]
  | some g =>
    obtain ⟨names,edges⟩ := inside g rfl
    have a := length_encList_sublist N names
    have b := length_encList_sublist E edges
    change (V g.1).length ≤ (V original.1).length at a
    change (Es g.2).length ≤ (Es (PairQuotient.pool original.1)).length at b
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) H S := by
  let init := (optionSome H).comp PairQuotient.normalize_poly
  let bound := (optionSome H).comp ((fst V Es).prod (PairQuotient.pool_poly.comp (fst V Es)))
  let counter : ComputableInPolyTime fuel H U :=
    unary_add' ((length_list N).comp (fst V Es)) (const (encOut := U) 1)
  let tick : ComputableInPolyTime (fun p : Graph × Option Graph => advance cap p.2) (encPair H S) S :=
    (advance_poly cap).comp (snd H S)
  exact (iterateWith_spec (step := fun _ st => advance cap st) (id' (encIn := H)) counter init tick
    (fun g _ s => PairQuotient.Within g s) PairQuotient.initial_within (fun _ _ _ _ h => advance_within h)
    (size := fun g => (S (some (g.1,PairQuotient.pool g.1))).length) bound.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
