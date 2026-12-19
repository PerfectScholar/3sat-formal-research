import ResidualNeighborhoodFreeBatch

namespace CanonicalResidual.TwoTerminal.NeighborhoodBatch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (casesAt casesAt_poly)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard
  (units_poly)

set_option maxHeartbeats 900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev Z := encPair K K
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev A := encPair C K
private abbrev Q := encPair C Z

private theorem footprint_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => footprint p.1 p.2)
    (encPair C N) K := by
  have one := cons' (snd C N) (const (encOut := K) [])
  exact (CNF.computableInPolyTime_distinctVars encNat).comp (localRows_poly.comp ((fst C N).prod one))

private theorem leaving_poly : ComputableInPolyTime (fun p : CNF Nat × Names => leaving p.1 p.2) A K := by
  let d := encPair A R
  let input := fst d L
  let xs := input.fst'.snd'
  let l := (snd d L).fst'
  have within := allWithInput (test := fun (p : (CNF Nat × Names) × Clause Nat) l => p.1.2.contains l.1)
    (snd A R) (contains xs l)
  have isBad : ComputableInPolyTime (fun p : (CNF Nat × Names) × Clause Nat =>
      !(p.2.all (fun l => p.1.2.contains l.1))) (encPair A R) B := bool_not.comp within
  have bad := filterWithInput (test := fun (p : CNF Nat × Names) r => !(r.all (fun l => p.2.contains l.1)))
    (fst C K) isBad
  exact (CNF.computableInPolyTime_distinctVars encNat).comp bad

private theorem region_poly : ComputableInPolyTime (fun p : CNF Nat × Names => region p.1 p.2) A Z := by
  let data := encPair K K
  let lookup := contains (fst data N).snd' (snd data N)
  have border := filterWithInput (test := fun (p : Names × Names) v => p.2.contains v) (fst K K) lookup
  have inside := filterWithInput (test := fun (p : Names × Names) v => !p.2.contains v) (fst K K) (bool_not.comp lookup)
  exact (border.prod inside).comp ((snd C K).prod leaving_poly)

private theorem candidates_poly : ComputableInPolyTime candidates C (encList Z) := by
  have fromSeed := region_poly.comp ((fst C N).prod footprint_poly)
  exact mapWithInput (CNF.computableInPolyTime_distinctVars encNat) fromSeed

private theorem query_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Zone) × List Bool => query p.1.1 p.1.2 p.2) (encPair Q W) C := by
  let input := fst Q W
  have body := localRows_poly.comp (input.fst'.prod input.snd'.snd')
  have pins := units_poly.comp (input.snd'.fst'.prod (snd Q W))
  exact listAppend' body pins

theorem check_poly (width cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Zone => check width cap p.1 p.2) Q B := by
  let zone := snd C Z
  have border := unary_le' ((length_list N).comp zone.fst') (const width)
  have inside := unary_le' ((length_list N).comp zone.snd') (const cap)
  have table := (casesAt_poly width).comp zone.fst'
  have accepts := bool_not.comp ((Probe.scan_poly (width+cap)).comp query_poly)
  exact bool_and' (bool_and' border inside) (allWithInput table accepts)

theorem selected_poly (width cap : Nat) : ComputableInPolyTime (selected width cap) C (encList Z) :=
  filterWithInput ((AutarkyProfile.dedup_poly Z).comp candidates_poly) (check_poly width cap)

theorem run_poly (width cap : Nat) : ComputableInPolyTime (run width cap) C C := by
  have projection := (map (snd K K)).comp (selected_poly width cap)
  have merged := (flatten N).comp projection
  exact outsideRows_poly.comp (id'.prod merged)

end CanonicalResidual.TwoTerminal.NeighborhoodBatch
