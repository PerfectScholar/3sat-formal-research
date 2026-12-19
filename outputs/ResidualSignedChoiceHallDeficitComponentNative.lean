import ResidualSignedChoiceHallDeficitComponentScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family encFamily)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components_poly resources resources_poly)

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev P := encSignQuery
private abbrev O := encOption B
private abbrev ColorEnc := encSum encNat ConflictTransversal.encVertex
private abbrev Resources := encList ColorEnc
private abbrev A := encPair (encPair U (encOption U)) (encList Resources)
private abbrev F := encFamily
private abbrev FS := encList F

private theorem tag_poly : ComputableInPolyTime tag (encPair M U) A := by
  let opts := fst M U
  have id := (snd M U).prod (const (encOut := encOption U) none)
  have pool := (map (sumInl N ConflictTransversal.encVertex)).comp (listAppend' opts.fst' opts.snd')
  exact id.prod (cons' pool (const []))

theorem cells_poly : ComputableInPolyTime cells P F :=
  (map tag_poly).comp ((zipIdx M).comp (snd V (encPair V Ms)).snd')

theorem split_poly : ComputableInPolyTime split P FS := components_poly.comp cells_poly

theorem keep_poly : ComputableInPolyTime (fun p : Family × List Nat => keep p.1 p.2) (encPair F V) V := by
  let input := encPair F V
  have owned := resources_poly.comp (fst input N).fst'
  have k := (sumInl N ConflictTransversal.encVertex).comp (snd input N)
  exact filterWithInput (test := fun (p : Family × List Nat) k => (resources p.1).contains (.inl k))
    (snd F V) (contains owned k)

private theorem readPair_poly : ComputableInPolyTime (fun p : SignQuery × Cell => readPair p.1 p.2)
    (encPair P A) M :=
  listGetDWithInput (fst P A).snd'.snd' (snd P A).fst'.fst' ([],[])

theorem subQuery_poly : ComputableInPolyTime (fun p : SignQuery × Family => subQuery p.1 p.2)
    (encPair P F) P := by
  let q := fst P F
  let block := snd P F
  let picked := fst (encPair P F) A
  have available := keep_poly.comp (block.prod q.fst')
  have required := keep_poly.comp (block.prod q.snd'.fst')
  have localRows := mapWithInput (f := fun (p : SignQuery × Family) c => readPair p.1 c) block
    (readPair_poly.comp (picked.fst'.prod (snd (encPair P F) A)))
  exact available.prod (required.prod localRows)

theorem coverGate_poly : ComputableInPolyTime coverGate P B := by
  let k := (sumInl N ConflictTransversal.encVertex).comp (snd P N)
  let offered := resources_poly.comp (cells_poly.comp (fst P N))
  exact allWithInput (test := fun (q : SignQuery) k => (resources (cells q)).contains (.inl k))
    (snd V (encPair V Ms)).fst' (contains offered k)

theorem localSolve_poly : ComputableInPolyTime localSolve P O :=
  PairSaturation.gate_poly.ite PairSaturation.solve_poly PairSaturation.decideOne_poly

theorem settle_poly : ComputableInPolyTime settle (encList O) O := by
  let input := encList O
  have rejected := contains (id' (encIn := input)) (const (some false))
  have accepted := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true)
    (id' (encIn := input)) (beq (snd input O) (const (some true)))
  exact rejected.ite (const (some false)) (accepted.ite (const (some true)) (const none))

theorem run_poly : ComputableInPolyTime run P O := by
  have localResults := mapWithInput (f := fun (q : SignQuery) b => localSolve (subQuery q b))
    split_poly (localSolve_poly.comp subQuery_poly)
  exact coverGate_poly.ite (settle_poly.comp localResults) (const (some false))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents
