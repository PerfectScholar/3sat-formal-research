import ResidualUnitBankAdaptiveSharedGateBinaryRelaxationSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile valueAt)
open SharedDenials (Report restrictAt)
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
private abbrev Scr := encPair Ent P
private abbrev ES := encList Scr
private abbrev R := encPair E (encPair ES P)
private abbrev RS := encList R
private abbrev S := encPair C RS
private abbrev Rep := encPair P KS
private abbrev Out := encPair Rep C

private theorem restricted_poly (b : Bits) : ComputableInPolyTime (restrictAt · b) Q C := by
  let pins := snd C E
  have left := TwoTerminal.restrict_poly.comp ((fst C E).prod (pins.fst'.prod (const b.1)))
  exact TwoTerminal.restrict_poly.comp (left.prod (pins.snd'.prod (const b.2)))

private theorem small_rows_poly : ComputableInPolyTime CrossDenials.smallRows C C :=
  filter (unary_le' (length_list BatchBinary.encLit) (const 2))

theorem core_poly (b : Bits) : ComputableInPolyTime (core · b) Q C :=
  small_rows_poly.comp (restricted_poly b)

theorem reply_poly (b : Bits) : ComputableInPolyTime (reply · b) Q O :=
  (TwoSAT.computableInPolyTime_solve.comp (core_poly b)).ite (const none) (const (some false))

theorem learned_poly : ComputableInPolyTime learned Q C := by
  have profile : ComputableInPolyTime
      (fun q : Query => BinaryTorsoPath.TwoCut.tabulate (reply q)) Q P :=
    ((reply_poly (false,false)).prod (reply_poly (false,true))).prod
      ((reply_poly (true,false)).prod (reply_poly (true,true)))
  exact (PairPart.emit_poly.comp ((snd C E).prod profile)).of_enc_eq (g := learned) (fun _ => rfl)

private theorem pooled_additions_poly : ComputableInPolyTime
    (fun p : CNF Nat × List Record => p.2.flatMap (fun r => learned (p.1,r.1))) (encPair C RS) C := by
  let ctx := encPair C RS
  have next : ComputableInPolyTime (fun p : (CNF Nat × List Record) × Record => learned (p.1.1,p.2.1))
      (encPair ctx R) C := learned_poly.comp ((fst ctx R).fst'.prod (snd ctx R).fst')
  exact flatMapWithInput (f := fun p r => learned (p.1,r.1)) (snd C RS) next

theorem additions_poly : ComputableInPolyTime (fun p : CNF Nat × Snapshot => additions p.1 p.2) (encPair C S) C := by
  have pooled : ComputableInPolyTime (fun p : CNF Nat × Snapshot => (p.1 ++ p.2.1,p.2.2))
      (encPair C S) (encPair C RS) :=
    (listAppend' (fst C S) (snd C S).fst').prod (snd C S).snd'
  exact (pooled_additions_poly.comp pooled).of_enc_eq (g := fun p : CNF Nat × Snapshot => additions p.1 p.2) (fun _ => rfl)

theorem grow_poly : ComputableInPolyTime (fun p : CNF Nat × Snapshot => grow p.1 p.2) (encPair C S) S := by
  let previous := snd C S
  have rows := (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' previous.fst' additions_poly)
  exact rows.prod previous.snd'

theorem snapshot_poly : ComputableInPolyTime snapshot C S := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,BinaryCells.snapshot f)) C (encPair C S) :=
    id'.prod BinaryCells.snapshot_poly
  exact (grow_poly.comp input).of_enc_eq (g := snapshot) (fun _ => rfl)

private theorem offer_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Record => offer p.1.1 p.1.2 p.2)
    (encPair (encPair C C) R) (encOption Out) := by
  let source := fst (encPair C C) R
  let r := snd (encPair C C) R
  have produced := BinaryCells.select_poly.comp (source.snd'.prod r)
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

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation
