import ResidualProbeSharedSeedPairCoverRookLayout
import ResidualProbeSharedSeedPairCoverCliqueRungNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (readWeight)
open WeightedTwins (readWeight_poly)
open CliqueRungs (edgeIn)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encPair N E
private abbrev L := encList C

set_option maxHeartbeats 1500000

theorem total_poly : ComputableInPolyTime (fun p : Edges × Layout => total p.1 p.2) (encPair Es L) N := by
  let input := encPair Es L
  let req := fst input N
  have names := (map (fst N E)).comp (snd Es L)
  have priced := mapWithInput (f := fun (p : Edges × Layout) v => readWeight p.1 v)
    names (readWeight_poly.comp (req.fst'.prod (snd input N)))
  exact binary_sum.comp priced

theorem shape_poly : ComputableInPolyTime shape L B := by
  let c := snd L C
  have ids := map (fst N E)
  have coordinates := map (snd N E)
  have uniqIds := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp ids)
  have uniqPlaces := (length_list E).comp ((AutarkyProfile.dedup_poly E).comp coordinates)
  have n := length_list C
  have binarySize := unary_to_binary.comp (n.comp (fst L C))
  have bounded := bool_and' (binary_lt' c.snd'.fst' binarySize) (binary_lt' c.snd'.snd' binarySize)
  have sized := allWithInput (test := fun (cs : Layout) c =>
    decide (c.2.1 < cs.length) && decide (c.2.2 < cs.length)) id' bounded
  exact bool_and' (beq uniqIds n) (bool_and' (beq uniqPlaces n) sized)

theorem conflict_poly :
    ComputableInPolyTime (fun p : Cell × Cell => conflict p.1 p.2) (encPair C C) B := by
  let a := fst C C
  let b := snd C C
  exact bool_and' (bool_not.comp (beq a.fst' b.fst'))
    (bool_or' (beq a.snd'.fst' b.snd'.fst') (beq a.snd'.snd' b.snd'.snd'))

theorem byLabel_poly :
    ComputableInPolyTime (fun p : Layout × Nat => byLabel p.1 p.2) (encPair L N) (encOption C) := by
  let pair := encPair L N
  exact findWithInput (test := fun (p : Layout × Nat) a => a.1 == p.2)
    (fst L N) (beq (snd pair C).fst' (fst pair C).snd')

private theorem permitted_poly :
    ComputableInPolyTime (fun p : Layout × (Nat × Nat) => permitted p.1 p.2) (encPair L E) B := by
  let key := encPair L E
  let left := byLabel_poly.comp ((fst L E).prod (snd L E).fst')
  let right := byLabel_poly.comp ((fst L E).prod (snd L E).snd')
  let withLeft := encPair key C
  let withBoth := encPair withLeft C
  have both := conflict_poly.comp ((fst withLeft C).snd'.prod (snd withLeft C))
  have inner := optionElimWithInput (body := fun (p : (Layout × (Nat × Nat)) × Cell) b =>
    conflict p.2 b) (right.comp (fst key C)) (const false) both
  exact (optionElimWithInput (body := fun (p : Layout × (Nat × Nat)) a =>
    (byLabel p.1 p.2.2).elim false (conflict a)) left (const false) inner).of_enc_eq (fun p => by
      cases h₁ : byLabel p.1 p.2.1 <;> cases h₂ : byLabel p.1 p.2.2 <;> simp [permitted,h₁,h₂])

theorem check_poly :
    ComputableInPolyTime (fun p : Edges × Layout => check p.1 p.2) (encPair Es L) B := by
  let I := encPair Es L
  let req := fst I E
  let pair := snd I E
  have allowed := allWithInput (test := fun (p : Edges × Layout) e => permitted p.2 e)
    (fst Es L) (permitted_poly.comp (req.snd'.prod pair))
  let pairReq := encPair I C
  let row := fst pairReq C
  let col := snd pairReq C
  have clash := conflict_poly.comp (row.snd'.prod col)
  have meets := CliqueRungs.edgeIn_poly.comp (row.fst'.fst'.prod (row.snd'.fst'.prod col.fst'))
  have pairs := allWithInput (test := fun (p : (Edges × Layout) × Cell) b =>
    !conflict p.2 b || edgeIn p.1.1 (p.2.1,b.1)) (fst I C).snd' (bool_or' (bool_not.comp clash) meets)
  have covers := allWithInput (test := fun (p : Edges × Layout) a =>
    p.2.all (fun b => !conflict a b || edgeIn p.1 (a.1,b.1))) (snd Es L) pairs
  exact bool_and' (shape_poly.comp (snd Es L)) (bool_and' allowed covers)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
