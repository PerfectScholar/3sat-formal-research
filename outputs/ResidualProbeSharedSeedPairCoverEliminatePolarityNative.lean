import ResidualProbeSharedSeedPairCoverEliminatePolarity

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Polarity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T
private abbrev P := encPair Ns Ns
private abbrev Bit := encPair N B

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime CoverEliminate.read

private theorem force_poly :
    ComputableInPolyTime (fun p : Names × Nat × Bool => force p.1 p.2.1 p.2.2)
      (encPair Ns Bit) Ns := by
  let d := encPair Ns Bit
  let root := fst d N
  let same := beq (snd d N) root.snd'.fst'
  let remove := filterWithInput (test := fun (p : Names × Nat × Bool) x => x != p.2.1)
    (fst Ns Bit) (bool_not.comp same)
  unfold force
  exact (snd Ns Bit).snd'.ite (cons' (snd Ns Bit).fst' (fst Ns Bit)) remove

private theorem preserves_poly :
    ComputableInPolyTime (fun p : Table × Nat × Bool => preserves p.1 p.2.1 p.2.2)
      (encPair T Bit) B := by
  let d := encPair T Bit
  let args := fst d Ns
  let key := snd d Ns
  let before := read_poly.comp (key.prod args.fst')
  let after := read_poly.comp ((force_poly.comp (key.prod args.snd')).prod args.fst')
  let zero := const (encIn := encPair d Ns) (encOut := N) 0
  let okay := bool_or' (bool_not.comp (beq before zero)) (beq after zero)
  unfold preserves
  exact allWithInput
    (test := fun (p : Table × Nat × Bool) key => read key p.1 != 0 || read (force key p.2.1 p.2.2) p.1 == 0)
    ((Pendant.alternatives_poly 3).comp (fst T Bit).fst') okay

private theorem safe_poly :
    ComputableInPolyTime (fun p : Network × Nat × Bool => safe p.1 p.2.1 p.2.2)
      (encPair F Bit) B := by
  let d := encPair F Bit
  let root := fst d T
  let tile := snd d T
  let inScope := contains tile.fst' root.snd'.fst'
  let guard := filterWithInput (test := fun (p : Network × Nat × Bool) t => t.1.contains p.2.1)
    (fst F Bit) inScope
  let checked := preserves_poly.comp (tile.prod root.snd')
  unfold safe bucket
  exact allWithInput (test := fun (p : Network × Nat × Bool) t => preserves t p.2.1 p.2.2)
    guard checked

theorem fixes_poly : ComputableInPolyTime fixes F P := by
  let choose (bit : Bool) :=
    filterWithInput (test := fun (ts : Network) v => safe ts v bit) names_poly
      (safe_poly.comp ((fst F N).prod ((snd F N).prod (const (encOut := B) bit))))
  unfold fixes
  exact (choose false).prod (choose true)

private theorem patch_poly :
    ComputableInPolyTime (fun p : Pins × Names => patch p.1 p.2) (encPair P Ns) Ns := by
  let d := encPair P Ns
  let member := contains (fst d N).fst'.fst' (snd d N)
  let keep := filterWithInput (test := fun (p : Pins × Names) v => !p.1.1.contains v)
    (snd P Ns) (bool_not.comp member)
  unfold patch
  exact listAppend' (fst P Ns).snd' keep

private theorem trim_poly :
    ComputableInPolyTime (fun p : Pins × Names => trim p.1 p.2) (encPair P Ns) Ns := by
  let d := encPair P Ns
  let pins := (fst d N).fst'
  let x := snd d N
  let seen := bool_or' (contains pins.fst' x) (contains pins.snd' x)
  unfold trim
  exact filterWithInput (test := fun (p : Pins × Names) x => !(p.1.1.contains x || p.1.2.contains x))
    (snd P Ns) (bool_not.comp seen)

theorem foldTable_poly :
    ComputableInPolyTime (fun p : Pins × Table => foldTable p.1 p.2) (encPair P T) T := by
  let d := encPair P T
  let scope := trim_poly.comp ((fst P T).prod (snd P T).fst')
  let config := fst d Ns
  let patched := patch_poly.comp (config.fst'.prod (snd d Ns))
  unfold foldTable
  exact tableOf_poly 3 scope (read_poly.comp (patched.prod config.snd'))

theorem compress_poly : ComputableInPolyTime compress F F := by
  let data := (id' (encIn := F)).prod fixes_poly
  let args := fst (encPair F P) T
  let each := foldTable_poly.comp (args.snd'.prod (snd (encPair F P) T))
  unfold compress
  exact (mapWithInput (f := fun (p : Network × Pins) t => foldTable p.2 t) (fst F P) each).comp data

#print axioms fixes_poly
#print axioms compress_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Polarity
