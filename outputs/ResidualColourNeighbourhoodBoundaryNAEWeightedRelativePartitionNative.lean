import ResidualColourNeighbourhoodBoundaryNAEWeightedRelativePartition

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev Ps := encPair I (encPair I I)
private abbrev X := encPair L (encPair R Ps)

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem relative_rows_poly : ComputableInPolyTime
    (fun p : Lit×Row×Prices=>relativeRows p.1 p.2.1 p.2.2) X Ws := by
  let anchor := fst L (encPair R Ps)
  let tail := (snd L (encPair R Ps)).fst'
  let p := (snd L (encPair R Ps)).snd'
  let pos := p.fst'
  let neg := p.snd'.fst'
  let mid := p.snd'.snd'
  let head := listHeadDWithInput tail anchor
  let rest := (listTail L).comp tail
  let flipped := (map literal_flip_poly).comp tail
  let flipRest := (map literal_flip_poly).comp rest
  let flipHead := literal_flip_poly.comp head
  let anchorRow := cons' anchor (const (encOut:=R) [])
  let basePos := cons' anchor (cons' head (const (encOut:=R) []))
  let baseNeg := cons' anchor (cons' flipHead (const (encOut:=R) []))
  let yes := (cons' anchor tail).prod pos
  let no := (cons' anchor flipped).prod neg
  let left := first_mismatch_poly.comp (basePos.prod (rest.prod mid))
  let right := first_mismatch_poly.comp (baseNeg.prod (flipRest.prod mid))
  let full := cons' yes (cons' no (listAppend' left right))
  let empty := cons' (anchorRow.prod pos) (const (encOut:=Ws) [])
  refine (((listIsEmpty' L).comp tail).ite empty full).of_enc_eq ?_
  rintro ⟨a,ls,p⟩
  cases ls <;> simp [relativeRows,Function.comp_apply,List.headD]

#print axioms relative_rows_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative

