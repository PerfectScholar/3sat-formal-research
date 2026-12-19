import ResidualColourIntervalTileSearch
import ResidualColourIntervalTileCheckNative

namespace CanonicalResidual.ColourApexFold.IntervalTile

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (exterior)

private abbrev N := encName
private abbrev V := encNames
private abbrev O := encEnds
private abbrev P := encPorts
private abbrev H := encNetwork
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev HS := encPair H N
private abbrev Packed := encPair H (encPair N V)
private abbrev Check := encPair Packed V
private abbrev Offer := encPair N P
private abbrev R := encPair H (encPair N P)

set_option maxHeartbeats 700000

private theorem orientations_poly : ComputableInPolyTime orientations V (encList P) := by
  let data := id' (encIn := V)
  let size := length_list_binary N
  let a := (optionSome N).comp (listGetDWithInput data (const (encOut := encUnary) 0) 0)
  let b := (optionSome N).comp (listGetDWithInput data (const (encOut := encUnary) 1) 0)
  let absent := const (encIn := V) (encOut := O) (none : Option Nat)
  let empty := const (encIn := V) (encOut := encList P) ([] : List Ports)
  let noPort := cons' (absent.prod absent) empty
  let onePort := cons' (a.prod absent) (cons' (absent.prod a) empty)
  let twoPorts := cons' (a.prod b) (cons' (b.prod a) empty)
  let program := (beq size (const (encOut := N) 0)).ite noPort
    ((beq size (const (encOut := N) 1)).ite onePort ((beq size (const (encOut := N) 2)).ite twoPorts empty))
  apply program.of_enc_eq
  intro xs
  cases xs with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil => rfl
      | cons c rest => rfl

attribute [local irreducible] localMatch orientations in
private theorem check_poly : ComputableInPolyTime
    (fun p : (Graph × Nat × List Nat) × List Nat =>
      if !p.1.2.2.isEmpty && p.2.all (fun y => y < p.1.2.1) then
        (orientations p.2).find? (localMatch p.1.1 p.1.2.1 p.1.2.2)
      else none) Check (encOption P) := by
  let q := fst Packed V
  let regionNames := q.snd'.snd'
  let neighbours := snd Packed V
  let p := fst Check P
  let ports := snd Check P
  let data := p.fst'
  let signature := local_match_poly.comp
    (data.fst'.prod (data.snd'.fst'.prod (data.snd'.snd'.prod ports)))
  let choose := findWithInput (test := fun (p : (Graph × Nat × List Nat) × List Nat) ends =>
    localMatch p.1.1 p.1.2.1 p.1.2.2 ends) (orientations_poly.comp neighbours) signature
  let w := fst Check N
  let v := snd Check N
  let smaller := binary_lt' v w.fst'.snd'.fst'
  let below := allWithInput (test := fun (p : (Graph × Nat × List Nat) × List Nat) y => y < p.1.2.1)
    neighbours smaller
  let progress := bool_not.comp ((listIsEmpty' N).comp regionNames)
  exact (bool_and' progress below).ite choose (const (encOut := encOption P) none)

attribute [local irreducible] region boundary localMatch orientations in
theorem at_start_poly : ComputableInPolyTime (fun p : Graph × Nat => atStart p.1 p.2) HS (encOption P) := by
  let g := fst H N
  let s := snd H N
  let pack : ComputableInPolyTime (fun p : Graph × Nat => (p.1,p.2,region p.1 p.2)) HS Packed :=
    g.prod (s.prod region_poly)
  let v := id' (encIn := Packed)
  let bs := boundary_poly.comp (v.fst'.prod v.snd'.snd')
  exact check_poly.comp (((id' (encIn := Packed)).prod bs).comp pack)

theorem starts_poly : ComputableInPolyTime starts H V := by
  let a := fst N N
  let b := snd N N
  have proposed : ComputableInPolyTime (fun x : Nat => slots.map (x-·)) N V :=
    mapWithInput (f := fun (x j : Nat) => x-j) (const (encOut := V) slots) (binary_sub' a b)
  exact flatMapWithInput (f := fun (_ : Graph) x => slots.map (x-·))
    ((AutarkyProfile.dedup_poly N).comp (fst V Es)) (proposed.comp (snd H N))

attribute [local irreducible] atStart starts in
theorem viable_poly : ComputableInPolyTime viable H V :=
  filterWithInput (test := fun (g : Graph) s => (atStart g s).isSome)
    ((AutarkyProfile.dedup_poly N).comp starts_poly) (optionIsSome at_start_poly)

theorem greatest_poly : ComputableInPolyTime greatest H N := by
  let input := viable_poly.prod (const (encOut := Es) [])
  let bound := ApexLift.bound_poly.comp input
  exact (binary_sub' bound (const (encOut := N) 1)).of_enc_eq (fun g => by simp [greatest,ApexLift.bound])

attribute [local irreducible] atStart greatest in
theorem locate_poly : ComputableInPolyTime locate H (encOption Offer) := by
  have locateAt : ComputableInPolyTime (fun p : Graph × Nat => (atStart p.1 p.2).map (p.2,·)) HS (encOption Offer) :=
    optionMapWithInput (f := fun (p : Graph × Nat) ports => (p.2,ports)) at_start_poly ((fst HS P).snd'.prod (snd HS P))
  exact locateAt.comp ((id' (encIn := H)).prod greatest_poly)

private theorem exterior_poly : ComputableInPolyTime (fun p : Graph × List Nat => exterior p.1 p.2) (encPair H V) H := by
  let t := encPair H V
  let p := fst t N
  let x := snd t N
  let keep := bool_not.comp (contains p.snd' x)
  have names := filterWithInput (test := fun (p : Graph × List Nat) x => !p.2.contains x) (fst H V).fst' keep
  exact induce_poly.comp ((fst H V).prod names)

attribute [local irreducible] full region exterior in
theorem output_poly : ComputableInPolyTime (fun p : Graph × Nat × Ports => output p.1 p.2.1 p.2.2) R H := by
  let g := fst H (encPair N P)
  let s := (snd H (encPair N P)).fst'
  let ports := (snd H (encPair N P)).snd'
  let found := g.prod s
  let outside := exterior_poly.comp (g.prod (region_poly.comp found))
  let useEdge := bool_and' (full_poly.comp found) (bool_and' (optionIsSome ports.fst') (optionIsSome ports.snd'))
  let a := optionGetDWithInput ports.fst' (const (encOut := N) 0)
  let b := optionGetDWithInput ports.snd' (const (encOut := N) 0)
  let add := PairQuotient.add_edge_poly.comp (outside.prod (a.prod b))
  exact (PairQuotient.normalize_poly.comp (useEdge.ite add outside)).of_enc_eq (fun p => by
    obtain ⟨g,s,a,b⟩ := p
    by_cases allLive : full g s = true <;> cases a <;> cases b <;> simp [output,closing,allLive])

attribute [local irreducible] locate output in
theorem step_poly : ComputableInPolyTime step H H := by
  let g := fst H Offer
  let p := snd H Offer
  let applyOutput := output_poly.comp (g.prod p)
  exact (optionElimWithInput (body := fun (g : Graph) (m : Nat × Ports) => output g m.1 m.2) locate_poly
    (id' (encIn := H)) applyOutput).of_enc_eq (fun g => by cases h : locate g <;> simp [step,h])

end CanonicalResidual.ColourApexFold.IntervalTile
