import ResidualUnitBankAdaptiveSharedGateSharedDenialsSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Query Bits valueAt)
open TwoTerminal (Names localRows bits)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2100000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev K := encList N
private abbrev KS := encList K
private abbrev V := encPair B B
private abbrev P := encPair (encPair O O) (encPair O O)
private abbrev PinsCode := encPair N N
private abbrev Q := encPair C PinsCode
private abbrev F := encPair C C
private abbrev T := encPair F F
private abbrev E := encPair K (encPair C T)
private abbrev ES := encList E
private abbrev SamplesCode := encList (encPair N K)
private abbrev Rep := encPair P KS
private abbrev Out := encPair Rep C

private theorem restrict_at_poly (b : Bits) : ComputableInPolyTime (fun p : Query => restrictAt p b) Q C := by
  let pins := snd C PinsCode
  have left := TwoTerminal.restrict_poly.comp ((fst C PinsCode).prod (pins.fst'.prod (const b.1)))
  exact TwoTerminal.restrict_poly.comp (left.prod (pins.snd'.prod (const b.2)))

theorem make_cells_poly : ComputableInPolyTime makeCells Q T :=
  ((restrict_at_poly (false,false)).prod (restrict_at_poly (false,true))).prod
    ((restrict_at_poly (true,false)).prod (restrict_at_poly (true,true)))

private theorem read_poly : ComputableInPolyTime (fun p : Cells × Bits => read p.1 p.2) (encPair T V) C := by
  let words := snd T V
  let all := fst T V
  let pair := words.fst'.ite all.snd' all.fst'
  exact words.snd'.ite pair.snd' pair.fst'

theorem prepare_entry_poly : ComputableInPolyTime (fun p : Query × Names => prepareEntry p.1 p.2)
    (encPair Q K) E := by
  let q := fst Q K
  let s := snd Q K
  let ctx := snd K Q
  have assembled := (fst K Q).prod (ctx.fst'.prod (make_cells_poly.comp ctx))
  have localPart := TwoTerminal.localRows_poly.comp (q.fst'.prod s)
  exact assembled.comp (s.prod (localPart.prod q.snd'))

theorem entries_poly : ComputableInPolyTime entries Q ES :=
  mapWithInput (f := prepareEntry) BinaryTorsoPath.TwoCut.regions_poly prepare_entry_poly

theorem denied_at_poly : ComputableInPolyTime (fun p : List Entry × Bits => deniedAt p.1 p.2) (encPair ES V) B := by
  let batch := encPair ES V
  let word := (fst batch E).snd'
  let region := (snd batch E).snd'.snd'
  have test : ComputableInPolyTime (fun p : (List Entry × Bits) × Entry => Probe.scan 0 (read p.2.2.2 p.1.2))
      (encPair batch E) B := (Probe.scan_poly 0).comp (read_poly.comp (region.prod word))
  exact anyWithInput (test := fun (p : List Entry × Bits) (e : Entry) => Probe.scan 0 (read e.2.2 p.2))
    (fst ES V) test

private theorem excluded_cell_poly (b : Bits) : ComputableInPolyTime
    (fun es => if deniedAt es b then some false else none) ES O :=
  (denied_at_poly.comp (id'.prod (const b))).ite (const (some false)) (const none)

theorem exclusions_poly : ComputableInPolyTime exclusions ES P :=
  ((excluded_cell_poly (false,false)).prod (excluded_cell_poly (false,true))).prod
    ((excluded_cell_poly (true,false)).prod (excluded_cell_poly (true,true)))

private theorem value_poly : ComputableInPolyTime (fun p : BinaryTorsoPath.TwoCut.Profile × Bits => valueAt p.2 p.1)
    (encPair P V) O := by
  let word := snd P V
  let cells := fst P V
  let pair := word.fst'.ite cells.snd' cells.fst'
  exact word.snd'.ite pair.snd' pair.fst'

private theorem passes_bank_poly : ComputableInPolyTime
    (fun x : (BinaryTorsoPath.TwoCut.Profile × Entry) × PairPart.Samples =>
      bits.all fun b => if valueAt b x.1.1 == some false then true else PairPart.witnesses (read x.1.2.2.2 b) x.2)
    (encPair (encPair P E) SamplesCode) B := by
  let ctx := encPair (encPair P E) SamplesCode
  let data := fst ctx V
  let cell := snd ctx V
  let mask := data.fst'.fst'
  let rows := data.fst'.snd'.snd'.snd'
  have skip := beq (value_poly.comp (mask.prod cell)) (const (some false))
  have phase := read_poly.comp (rows.prod cell)
  have test := PairPart.witnesses_poly.comp (phase.prod data.snd')
  exact allWithInput (const bits) (skip.ite (const true) test)

theorem passes_poly : ComputableInPolyTime (fun p : BinaryTorsoPath.TwoCut.Profile × Entry => passes p.1 p.2)
    (encPair P E) B := by
  let e := snd P E
  have samples := PairPart.bank_poly.comp (e.snd'.fst'.prod e.fst')
  exact passes_bank_poly.comp (id'.prod samples)

private theorem selected_names_poly : ComputableInPolyTime
    (fun p : BinaryTorsoPath.TwoCut.Profile × List Entry => (p.2.filter (passes p.1)).map Prod.fst)
    (encPair P ES) KS := by
  let ctx := encPair P ES
  let site := fst ctx E
  let entry := snd ctx E
  have test := passes_poly.comp (site.fst'.prod entry)
  have select := filterWithInput (test := fun (x : BinaryTorsoPath.TwoCut.Profile × List Entry) e => passes x.1 e)
    (snd P ES) test
  exact (map (fst K (encPair C T))).comp select

attribute [local irreducible] ComputableInPolyTime in
theorem share_poly : ComputableInPolyTime share ES Rep := by
  have masked : ComputableInPolyTime (fun es => (exclusions es,es)) ES (encPair P ES) :=
    exclusions_poly.prod id'
  have readout : ComputableInPolyTime (fun p : BinaryTorsoPath.TwoCut.Profile × List Entry =>
      (p.1,(p.2.filter (passes p.1)).map Prod.fst)) (encPair P ES) Rep :=
    (fst P ES).prod selected_names_poly
  exact readout.comp masked

theorem report_poly : ComputableInPolyTime report Q Rep := share_poly.comp entries_poly

theorem rebuild_poly : ComputableInPolyTime (fun p : Query × Report => rebuild p.1 p.2) (encPair Q Rep) C := by
  let q := fst Q Rep
  let r := snd Q Rep
  have removed := (flatten N).comp r.snd'
  have keep := TwoTerminal.outsideRows_poly.comp (q.fst'.prod removed)
  have guards := PairPart.emit_poly.comp (q.snd'.prod r.fst')
  exact (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' keep guards)

theorem use_report_poly : ComputableInPolyTime (fun p : Query × Report => useReport p.1 p.2) (encPair Q Rep) (encOption Out) := by
  let r := snd Q Rep
  have empty := (listIsEmpty' K).comp r.snd'
  have present := (optionSome Out).comp (r.prod rebuild_poly)
  exact empty.ite (const none) present

theorem offer_poly : ComputableInPolyTime offer Q (encOption Out) := by
  let p := snd C PinsCode
  exact (beq p.fst' p.snd').ite (const none) (use_report_poly.comp (id'.prod report_poly))

theorem pick_poly : ComputableInPolyTime pick C (encOption Out) :=
  findSome_poly (encC := C) (encO := Out) (offer := fun f pins => offer (f,pins))
    BinaryTorsoPath.TwoCut.candidates_poly offer_poly

theorem step_poly : ComputableInPolyTime step C C := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) (o : Offer) => o.2) pick_poly id'
    (snd C Out).snd'
  exact ScopeProjection.width_poly.ite run id'

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials
