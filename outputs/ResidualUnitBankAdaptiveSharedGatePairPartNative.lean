import ResidualUnitBankAdaptiveSharedGatePairPartSchedule

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows bits forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile tabulate valueAt)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1800000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev KQ := encPair Q K
private abbrev S := encPair N K
private abbrev SS := encList S
private abbrev W := encPair Q SS
private abbrev O := encOption B
private abbrev OP := encPair O O
private abbrev P := encPair OP OP
private abbrev V := encPair B B
private abbrev Out := encPair K C

theorem bank_poly : ComputableInPolyTime (fun p : CNF Nat × Names => sampleBank p.1 p.2) (encPair C K) SS := by
  let saved := fst (encPair C K) N
  let seed := snd (encPair C K) N
  have near := NeutralPart.neighbors_poly.comp (saved.fst'.prod seed)
  exact mapWithInput (f := fun (p : CNF Nat × Names) seed => (seed,NeutralPart.neighbors p.1 seed))
    (snd C K) (seed.prod near)

theorem witnesses_poly : ComputableInPolyTime (fun p : CNF Nat × Samples => witnesses p.1 p.2) (encPair C SS) B := by
  let input := encPair C SS
  let w := encPair input S
  let sample := (fst w N).snd'
  let slot := snd w N
  let bit := bool_or' (beq slot sample.fst') (bool_not.comp (contains sample.snd' slot))
  have eval := CNF.computableInPolyTime_eval
    (σ := fun (p : (CNF Nat × Samples) × Sample) x => NeutralPart.privateBit p.2.2 p.2.1 x)
    (fst input S).fst' bit
  exact anyWithInput (test := fun (p : CNF Nat × Samples) sample => p.1.eval
    (NeutralPart.privateBit sample.2 sample.1)) (snd C SS) eval

theorem classify_poly : ComputableInPolyTime (fun p : CNF Nat × Samples => classify p.1 p.2) (encPair C SS) O :=
  witnesses_poly.ite (const (some true)) (((Probe.scan_poly 0).comp (fst C SS)).ite (const (some false)) (const none))

theorem cell_poly (b : Bits) : ComputableInPolyTime (fun w => cell w b) W O := by
  let p := (fst Q SS).snd'
  have left := TwoTerminal.restrict_poly.comp ((fst Q SS).fst'.prod (p.fst'.prod (const b.1)))
  have both := TwoTerminal.restrict_poly.comp (left.prod (p.snd'.prod (const b.2)))
  exact classify_poly.comp (both.prod (snd Q SS))

theorem collect_poly : ComputableInPolyTime (fun p : Query × Names => collect p.1 p.2) KQ W := by
  let q := fst Q K
  let s := snd Q K
  have rows := TwoTerminal.localRows_poly.comp (q.fst'.prod s)
  let boxed := fst (encPair C K) E
  have assemble := (boxed.fst'.prod (snd (encPair C K) E)).prod (bank_poly.comp boxed)
  exact assemble.comp ((rows.prod s).prod q.snd')

theorem profile_poly : ComputableInPolyTime (fun p : Query × Names => profile p.1 p.2) KQ P := by
  have table : ComputableInPolyTime (fun w => tabulate (cell w)) W P :=
    ((cell_poly (false,false)).prod (cell_poly (false,true))).prod
      ((cell_poly (true,false)).prod (cell_poly (true,true)))
  exact table.comp collect_poly

private theorem value_poly : ComputableInPolyTime (fun p : Profile × Bits => valueAt p.2 p.1) (encPair P V) O := by
  let values := fst P V
  let b := snd P V
  let pair := b.fst'.ite values.snd' values.fst'
  exact b.snd'.ite pair.snd' pair.fst'

theorem complete_poly : ComputableInPolyTime complete P B :=
  allWithInput (const bits) (optionIsSome value_poly)

theorem emit_poly : ComputableInPolyTime (fun p : Pins × Profile => emit p.1 p.2) (encPair E P) C := by
  let input := encPair E P
  let p := fst input V
  let cell := snd input V
  have value := value_poly.comp (p.snd'.prod cell)
  have keep := filterWithInput (test := fun (x : Pins × Profile) b => valueAt b x.2 == some false)
    (const bits) (beq value (const (some false)))
  have x := p.fst'.fst'.prod (bool_not.comp cell.fst')
  have y := p.fst'.snd'.prod (bool_not.comp cell.snd')
  exact mapWithInput (f := fun (p : Pins × Profile) b => forbidden p.1 b) keep
    (cons' x (cons' y (const ([] : Clause Nat))))

private theorem render_poly :
    ComputableInPolyTime (fun p : (Query × Names) × Profile => render p.1.1 p.1.2 p.2) (encPair KQ P) C := by
  let args := fst KQ P
  let positions := args.fst'
  let kept := TwoTerminal.outsideRows_poly.comp (positions.fst'.prod args.snd')
  let report := emit_poly.comp (positions.snd'.prod (snd KQ P))
  exact (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' kept report)

theorem offer_poly : ComputableInPolyTime (fun p : Query × Names => offer p.1 p.2) KQ (encOption Out) := by
  let q := fst Q K
  let saved := fst KQ P
  let done := complete_poly.comp (snd KQ P)
  have result := (optionSome Out).comp (saved.snd'.prod render_poly)
  have process := (done.ite result (const none)).comp (id'.prod profile_poly)
  exact (beq q.snd'.fst' q.snd'.snd').ite (const none) process

theorem at_pair_poly : ComputableInPolyTime atPair Q (encOption Out) :=
  findSome_poly (encC := Q) (encO := Out) (offer := offer) BinaryTorsoPath.TwoCut.regions_poly offer_poly

theorem pick_poly : ComputableInPolyTime pick C (encOption Out) :=
  findSome_poly (encC := C) (encO := Out) (offer := fun f p => atPair (f,p))
    BinaryTorsoPath.TwoCut.candidates_poly at_pair_poly

theorem step_poly : ComputableInPolyTime step C C := by
  have reduce := optionElimWithInput (body := fun (_ : CNF Nat) (a : Offer) => a.2) pick_poly id'
    (snd C Out).snd'
  exact ScopeProjection.width_poly.ite reduce id'

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart
