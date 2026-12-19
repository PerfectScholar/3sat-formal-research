import ResidualBinaryTorsoArticulationContraction

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Q := encPair C N
private abbrev EP := encPair K (encPair B B)
private abbrev ES := encList EP
private abbrev P := encPair K (encPair O O)
private abbrev A := encPair Q ES

set_option maxHeartbeats 1600000

theorem packList_poly :
    ComputableInPolyTime (fun q : Names × Profile => (pack q.1 q.2).toList) P ES := by
  let profile := snd K (encPair O O)
  let outer := fst P B
  let inner := fst (encPair P B) B
  let hi := snd (encPair P B) B
  let names := inner.fst'.fst'
  let tuple := names.prod (inner.snd'.prod hi)
  have both := cons' tuple (const [] (encOut := ES))
  have second := optionElimWithInput (body := fun (p : (Names × Profile) × Bool) (v : Bool) =>
      [(p.1.1,p.2,v)]) (profile.snd'.comp outer) (const [] (encOut := ES)) both
  have first := optionElimWithInput (body := fun (q : Names × Profile) (v : Bool) =>
      q.2.2.elim [] (fun w => [(q.1,v,w)]))
    profile.fst' (const [] (encOut := ES)) second
  exact first.of_enc_eq (fun ⟨_,lo,hi⟩ => by cases lo <;> cases hi <;> rfl)

theorem selected_poly : ComputableInPolyTime selected Q ES := by
  let arg := fst Q K
  let region := snd Q K
  have collect := TwoTerminal.localRows_poly.comp (arg.fst'.prod region)
  have localResult := localProfile_poly.comp (collect.prod arg.snd')
  have emit := packList_poly.comp (region.prod localResult)
  exact (flatMapWithInput (f := fun (q : Query) s =>
    (pack s (localProfile (TwoTerminal.localRows q.1 s,q.2))).toList) regions_poly emit).of_enc_eq
    (fun q => by rw [selected,List.filterMap_eq_flatMap_toList])

theorem removed_poly : ComputableInPolyTime removed ES K :=
  (flatten N).comp (map (fst K (encPair B B)))

theorem boundaryRows_poly :
    ComputableInPolyTime (fun q : Nat × Bool × Bool => boundaryRows q.1 q.2.1 q.2.2)
      (encPair N (encPair B B)) C := by
  let root := fst N (encPair B B)
  let values := snd N (encPair B B)
  let unit (b : Bool) :=
    cons' (cons' (root.prod (const b (encOut := B))) (const ([] : Clause Nat))) (const ([] : CNF Nat))
  exact values.fst'.ite
    (values.snd'.ite (const ([] : CNF Nat)) (unit false))
    (values.snd'.ite (unit true) (const ([[]] : CNF Nat)))

theorem replace_poly : ComputableInPolyTime replace A C := by
  let q := fst Q ES
  let groups := snd Q ES
  let e := (snd A EP).snd'
  have zero := allWithInput (test := fun (_ : Certified) e => e.2.1) groups e.fst'
  have one := allWithInput (test := fun (_ : Certified) e => e.2.2) groups e.snd'
  have front := boundaryRows_poly.comp (q.snd'.prod (zero.prod one))
  have keep := TwoTerminal.outsideRows_poly.comp (q.fst'.prod (removed_poly.comp groups))
  exact listAppend' front keep

theorem contract_poly : ComputableInPolyTime contract Q C :=
  replace_poly.comp (id'.prod selected_poly)

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction
