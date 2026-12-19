import ResidualUnitBankAdaptiveSharedGateCrossDenialsSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile withBits)
open SharedDenials (Entry Report)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 450000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev K := encList N
private abbrev KS := encList K
private abbrev F := encPair C C
private abbrev T := encPair F F
private abbrev P := encPair (encPair O O) (encPair O O)
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev Ent := encPair K (encPair C T)
private abbrev ES := encList Ent
private abbrev R := encPair E (encPair ES P)
private abbrev RS := encList R
private abbrev S := encPair C RS
private abbrev Rep := encPair P KS
private abbrev Out := encPair Rep C

theorem pairs_poly : ComputableInPolyTime pairs C (encList E) :=
  (filter (binary_lt' (fst N N) (snd N N))).comp BinaryTorsoPath.TwoCut.candidates_poly

theorem record_poly : ComputableInPolyTime (fun p : Query => record p.1 p.2) Q R := by
  have pack : ComputableInPolyTime (fun p : Pins × List Entry => (p.1,p.2,SharedDenials.exclusions p.2))
      (encPair E ES) R :=
    (fst E ES).prod ((snd E ES).prod (SharedDenials.exclusions_poly.comp (snd E ES)))
  have loadEntries : ComputableInPolyTime (fun p : Query => (p.2,SharedDenials.entries p)) Q (encPair E ES) :=
    (snd C E).prod SharedDenials.entries_poly
  exact (pack.comp loadEntries).of_enc_eq (g := fun p : Query => record p.1 p.2) (fun _ => rfl)

theorem records_poly : ComputableInPolyTime records C RS :=
  mapWithInput (f := record) pairs_poly record_poly

private theorem learned_poly : ComputableInPolyTime learned R C :=
  PairPart.emit_poly.comp ((fst E (encPair ES P)).prod (snd E (encPair ES P)).snd')

private theorem small_rows_poly : ComputableInPolyTime smallRows C C :=
  filter (unary_le' (length_list BatchBinary.encLit) (const 2))

theorem background_poly : ComputableInPolyTime (fun p : CNF Nat × List Record => background p.1 p.2) S C := by
  have prior := small_rows_poly.comp (fst C RS)
  have derived : ComputableInPolyTime (fun p : Snapshot => p.2.flatMap learned) S C :=
    flatMapWithInput (f := fun (_ : Snapshot) (r : Record) => learned r) (snd C RS)
      (learned_poly.comp (snd S R))
  exact (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' prior derived)

theorem snapshot_poly : ComputableInPolyTime snapshot C S :=
  (background_poly.prod (snd C RS)).comp (id'.prod records_poly)

private theorem with_bits_poly (b : Bits) : ComputableInPolyTime (withBits · b) Q C := by
  let p := snd C E
  let r1 := cons' (p.fst'.prod (const b.1 (encOut := B))) (const ([] : Clause Nat))
  let r2 := cons' (p.snd'.prod (const b.2 (encOut := B))) (const ([] : Clause Nat))
  exact cons' r1 (cons' r2 (fst C E))

theorem binary_cell_poly (b : Bits) : ComputableInPolyTime (binaryCell · b) Q O :=
  (TwoSAT.computableInPolyTime_solve.comp (with_bits_poly b)).ite (const none) (const (some false))

theorem mask_poly : ComputableInPolyTime mask Q P :=
  ((binary_cell_poly (false,false)).prod (binary_cell_poly (false,true))).prod
    ((binary_cell_poly (true,false)).prod (binary_cell_poly (true,true)))

private theorem selected_names_poly : ComputableInPolyTime
    (fun p : Profile × List Entry => (p.2.filter (SharedDenials.passes p.1)).map Prod.fst) (encPair P ES) KS := by
  let x := fst (encPair P ES) Ent
  let e := snd (encPair P ES) Ent
  have checked := SharedDenials.passes_poly.comp (x.fst'.prod e)
  have chosen := filterWithInput (test := fun (p : Profile × List Entry) (e : Entry) => SharedDenials.passes p.1 e)
    (snd P ES) checked
  exact (map (fst K (encPair C T))).comp chosen

theorem select_poly : ComputableInPolyTime (fun p : CNF Nat × Record => select p.1 p.2) (encPair C R) Rep := by
  let r := snd C R
  have projected := mask_poly.comp ((fst C R).prod r.fst')
  have readout : ComputableInPolyTime (fun p : Profile × List Entry =>
      (p.1,(p.2.filter (SharedDenials.passes p.1)).map Prod.fst)) (encPair P ES) Rep :=
    (fst P ES).prod selected_names_poly
  exact readout.comp (projected.prod r.snd'.fst')

theorem use_report_poly : ComputableInPolyTime (fun p : Query × Report => useReport p.1 p.2)
    (encPair Q Rep) (encOption Out) := by
  let r := snd Q Rep
  have empty := (listIsEmpty' K).comp r.snd'
  have present := (optionSome Out).comp (r.prod SharedDenials.rebuild_poly)
  exact empty.ite (const none) present

private theorem offer_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Record => offer p.1.1 p.1.2 p.2)
    (encPair (encPair C C) R) (encOption Out) := by
  let source := fst (encPair C C) R
  let r := snd (encPair C C) R
  have produced := select_poly.comp (source.snd'.prod r)
  exact use_report_poly.comp ((source.fst'.prod r.fst').prod produced)

theorem choose_poly : ComputableInPolyTime (fun p : CNF Nat × Snapshot => choose p.1 p.2) (encPair C S) (encOption Out) := by
  let input := encPair C S
  let saved := fst input R
  let r := snd input R
  have arguments : ComputableInPolyTime (fun p : (CNF Nat × Snapshot) × Record => ((p.1.1,p.1.2.1),p.2))
      (encPair input R) (encPair (encPair C C) R) := (saved.fst'.prod saved.snd'.fst').prod r
  have queryTime : ComputableInPolyTime (fun p : (CNF Nat × Snapshot) × Record => offer p.1.1 p.1.2.1 p.2)
      (encPair input R) (encOption Out) := (offer_poly.comp arguments).of_enc_eq
        (g := fun p : (CNF Nat × Snapshot) × Record => offer p.1.1 p.1.2.1 p.2) (fun _ => rfl)
  have candidates : ComputableInPolyTime (fun p : CNF Nat × Snapshot => p.2.2) input RS := (snd C S).snd'
  have scan := findSome_poly (encA := R) (encC := input) (encO := Out)
    (offer := fun p r => offer p.1 p.2.1 r) candidates queryTime
  exact scan.of_enc_eq (g := fun p : CNF Nat × Snapshot => choose p.1 p.2) (fun _ => rfl)

theorem pick_poly : ComputableInPolyTime pick C (encOption Out) := by
  have packed : ComputableInPolyTime (fun f : CNF Nat => (f,snapshot f)) C (encPair C S) := id'.prod snapshot_poly
  exact (choose_poly.comp packed).of_enc_eq (g := pick) (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step C C := by
  have reduce := optionElimWithInput (body := fun (_ : CNF Nat) (o : Offer) => o.2) pick_poly id'
    (snd C Out).snd'
  exact ScopeProjection.width_poly.ite reduce id'

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials
