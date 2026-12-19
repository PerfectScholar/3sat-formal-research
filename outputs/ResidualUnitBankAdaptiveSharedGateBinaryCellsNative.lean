import ResidualUnitBankAdaptiveSharedGateBinaryCellsSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile valueAt)
open SharedDenials (Entry Report Cells read)
open TwoTerminal (bits)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 450000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encPair B B
private abbrev K := encList N
private abbrev KS := encList K
private abbrev F := encPair C C
private abbrev T := encPair F F
private abbrev P := encPair (encPair O O) (encPair O O)
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev Ent := encPair K (encPair C T)
private abbrev Scr := encPair Ent P
private abbrev ES := encList Scr
private abbrev Samples := encList (encPair N K)
private abbrev R := encPair E (encPair ES P)
private abbrev RS := encList R
private abbrev S := encPair C RS
private abbrev Rep := encPair P KS
private abbrev Out := encPair Rep C

theorem binary_poly : ComputableInPolyTime binary C B :=
  allWithInput id' ((unary_le' (length_list BatchBinary.encLit) (const 2)).comp (snd C BatchBinary.encRow))

theorem outcome_poly : ComputableInPolyTime outcome C O :=
  binary_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve)
    ((Probe.scan_poly 0).ite (const (some false)) (const none))

private theorem read_poly : ComputableInPolyTime (fun p : Cells × Bits => read p.1 p.2) (encPair T V) C := by
  let b := snd T V
  let cells := fst T V
  let row := b.fst'.ite cells.snd' cells.fst'
  exact b.snd'.ite row.snd' row.fst'

private theorem value_poly : ComputableInPolyTime (fun p : Profile × Bits => valueAt p.2 p.1) (encPair P V) O := by
  let b := snd P V
  let grid := fst P V
  let pair := b.fst'.ite grid.snd' grid.fst'
  exact b.snd'.ite pair.snd' pair.fst'

private theorem outcome_at_poly (b : Bits) :
    ComputableInPolyTime (fun e : Entry => outcome (read e.2.2 b)) Ent O :=
  outcome_poly.comp (read_poly.comp ((snd K (encPair C T)).snd'.prod (const b (encOut := V))))

theorem screen_poly : ComputableInPolyTime screen Ent Scr :=
  id'.prod (((outcome_at_poly (false,false)).prod (outcome_at_poly (false,true))).prod
    ((outcome_at_poly (true,false)).prod (outcome_at_poly (true,true))))

theorem seen_poly : ComputableInPolyTime seen Q ES :=
  (map screen_poly).comp SharedDenials.entries_poly

private theorem denied_poly (b : Bits) :
    ComputableInPolyTime (fun es => denied es b) ES B := by
  have test : ComputableInPolyTime (fun p : List Screened × Screened => valueAt b p.2.2 == some false)
      (encPair ES Scr) B :=
    beq (value_poly.comp ((snd ES Scr).snd'.prod (const b (encOut := V)))) (const (some false))
  exact anyWithInput (test := fun (_ : List Screened) e => valueAt b e.2 == some false) id' test

private theorem fused_at_poly (b : Bits) :
    ComputableInPolyTime (fun es => if denied es b then some false else none) ES O :=
  (denied_poly b).ite (const (some false)) (const none)

theorem fuse_poly : ComputableInPolyTime fuse ES P :=
  ((fused_at_poly (false,false)).prod (fused_at_poly (false,true))).prod
    ((fused_at_poly (true,false)).prod (fused_at_poly (true,true)))

theorem record_poly : ComputableInPolyTime (fun p : Query => record p.1 p.2) Q R := by
  have pack : ComputableInPolyTime (fun p : Pins × List Screened => (p.1,p.2,fuse p.2))
      (encPair E ES) R :=
    (fst E ES).prod ((snd E ES).prod (fuse_poly.comp (snd E ES)))
  have loadEntries : ComputableInPolyTime (fun p : Query => (p.2,seen p)) Q (encPair E ES) :=
    (snd C E).prod seen_poly
  exact (pack.comp loadEntries).of_enc_eq (g := fun p : Query => record p.1 p.2) (fun _ => rfl)

theorem records_poly : ComputableInPolyTime records C RS :=
  mapWithInput (f := record) CrossDenials.pairs_poly record_poly

private theorem learned_poly : ComputableInPolyTime learned R C :=
  PairPart.emit_poly.comp ((fst E (encPair ES P)).prod (snd E (encPair ES P)).snd')

private theorem small_rows_poly : ComputableInPolyTime CrossDenials.smallRows C C :=
  filter (unary_le' (length_list BatchBinary.encLit) (const 2))

theorem background_poly : ComputableInPolyTime (fun p : CNF Nat × List Record => background p.1 p.2) S C := by
  have prior := small_rows_poly.comp (fst C RS)
  have derived : ComputableInPolyTime (fun p : Snapshot => p.2.flatMap learned) S C :=
    flatMapWithInput (f := fun (_ : Snapshot) (r : Record) => learned r) (snd C RS)
      (learned_poly.comp (snd S R))
  exact (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' prior derived)

theorem snapshot_poly : ComputableInPolyTime snapshot C S :=
  (background_poly.prod (snd C RS)).comp (id'.prod records_poly)

private theorem accepts_bank_poly : ComputableInPolyTime
    (fun x : (Profile × Screened) × PairPart.Samples =>
      bits.all fun b => if valueAt b x.1.1 == some false then true
        else if valueAt b x.1.2.2 == some true then true
        else PairPart.witnesses (read x.1.2.1.2.2 b) x.2)
    (encPair (encPair P Scr) Samples) B := by
  let ctx := encPair (encPair P Scr) Samples
  let data := fst ctx V
  let cell := snd ctx V
  let mask := data.fst'.fst'
  let area := data.fst'.snd'
  have skip := beq (value_poly.comp (mask.prod cell)) (const (some false))
  have confirmed := beq (value_poly.comp (area.snd'.prod cell)) (const (some true))
  have phase := read_poly.comp (area.fst'.snd'.snd'.prod cell)
  have test := PairPart.witnesses_poly.comp (phase.prod data.snd')
  exact allWithInput (const bits) (skip.ite (const true) (confirmed.ite (const true) test))

theorem accepts_poly : ComputableInPolyTime (fun p : Profile × Screened => accepts p.1 p.2) (encPair P Scr) B := by
  let e := (snd P Scr).fst'
  have bank := PairPart.bank_poly.comp (e.snd'.fst'.prod e.fst')
  exact accepts_bank_poly.comp (id'.prod bank)

private theorem selected_names_poly : ComputableInPolyTime
    (fun p : Profile × List Screened => (p.2.filter (accepts p.1)).map (fun e => e.1.1)) (encPair P ES) KS := by
  let x := fst (encPair P ES) Scr
  let e := snd (encPair P ES) Scr
  have checked := accepts_poly.comp (x.fst'.prod e)
  have chosen := filterWithInput (test := fun (p : Profile × List Screened) (e : Screened) => accepts p.1 e)
    (snd P ES) checked
  exact (map (fst Ent P).fst').comp chosen

theorem select_poly : ComputableInPolyTime (fun p : CNF Nat × Record => select p.1 p.2) (encPair C R) Rep := by
  let r := snd C R
  have projected := CrossDenials.mask_poly.comp ((fst C R).prod r.fst')
  have readout : ComputableInPolyTime (fun p : Profile × List Screened =>
      (p.1,(p.2.filter (accepts p.1)).map (fun e => e.1.1))) (encPair P ES) Rep :=
    (fst P ES).prod selected_names_poly
  exact readout.comp (projected.prod r.snd'.fst')

private theorem offer_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Record => offer p.1.1 p.1.2 p.2)
    (encPair (encPair C C) R) (encOption Out) := by
  let source := fst (encPair C C) R
  let r := snd (encPair C C) R
  have produced := select_poly.comp (source.snd'.prod r)
  exact CrossDenials.use_report_poly.comp ((source.fst'.prod r.fst').prod produced)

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

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells
