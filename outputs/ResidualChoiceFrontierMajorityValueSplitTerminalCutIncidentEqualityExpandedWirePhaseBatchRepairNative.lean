import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchRepair
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSingleAttachmentNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch.Repair

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (encForm)
open Ports (Ends)
open Merge (Edges)

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev Q := encPair encForm E
private abbrev W := encPair E K
private abbrev A := encPair K G
private abbrev C := encPair Q G

theorem scopes_poly : ComputableInPolyTime (fun v : Query × Edges => scopes v.1 v.2) C (encList W) := by
  let i := fst C E
  let p := snd C E
  have group := Ports.Bundle.gathered_poly.comp (i.fst'.prod p)
  exact mapWithInput (f := fun (v : Query × Edges) p => (p,Ports.Bundle.gathered v.1 p))
    (snd Q G) (p.prod group)

private theorem exposed_poly : ComputableInPolyTime
    (fun p : (Ports.Names × Edges) × (Ports.Names × Nat) => exposed p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair A (encPair K N)) B := by
  let input := encPair A (encPair K N)
  let s := fst input N
  let y := snd input N
  have outside := bool_not.comp (contains s.snd'.fst' y)
  have linked := Merge.connected_poly.comp (s.fst'.snd'.prod (s.snd'.snd'.prod y))
  exact anyWithInput (test := fun (p : (Ports.Names × Edges) × (Ports.Names × Nat)) y =>
    !(p.2.1.contains y) && Merge.connected p.1.2 p.2.2 y) (fst A (encPair K N)).fst' (bool_and' outside linked)

private theorem generates_poly : ComputableInPolyTime
    (fun p : ((Ports.Names × Edges) × Ends) × Scope => generates p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair A E) W) B := by
  let input := fst (encPair A E) W
  let e := input.snd'
  let s := snd (encPair A E) W
  have seen := exposed_poly.comp (input.fst'.prod (s.snd'.prod e.fst'))
  exact (bool_and' (bool_and' (beq e.snd' s.fst'.fst') (contains s.snd' e.fst')) seen).of_enc_eq
    (fun _ => rfl)

private abbrev Tables := Ports.Names × List Scope × Edges × Edges
private abbrev T := encPair K (encPair (encList W) (encPair G G))

private def prepare (p : Query × Edges) : Tables :=
  (Ports.Closure.keys p.1,scopes p.1 p.2,Ports.BoundedFree.portPairs p.1,p.2)

private theorem prepare_poly : ComputableInPolyTime prepare C T := by
  let q := fst Q G
  exact (Ports.Closure.keys_poly.comp q).prod
    (scopes_poly.prod ((Ports.BoundedFree.portPairs_poly.comp q).prod (snd Q G)))

private def advancePrepared (p : Tables) (g : Edges) : Edges :=
  p.2.2.1.filter fun e => p.2.2.2.contains e || g.contains e || p.2.1.any (generates p.1 g e)

set_option maxHeartbeats 1500000 in
private theorem advancePrepared_poly :
    ComputableInPolyTime (fun p : Tables × Edges => advancePrepared p.1 p.2) (encPair T G) G := by
  let state := encPair T G
  let ctx := encPair state E
  let entry := fst ctx W
  let edge := entry.snd'
  let s := snd ctx W
  have data := entry.fst'
  have fire := generates_poly.comp (((data.fst'.fst'.prod data.snd').prod edge).prod s)
  let base := fst state E
  have someScope := anyWithInput (test := fun (p : (Tables × Edges) × Ends) s =>
    generates p.1.1.1 p.1.2 p.2 s) base.fst'.snd'.fst' fire
  let e := snd state E
  have known := bool_or' (contains base.fst'.snd'.snd'.snd' e) (contains base.snd' e)
  exact filterWithInput (test := fun (p : Tables × Edges) e =>
    p.1.2.2.2.contains e || p.2.contains e || p.1.2.1.any (generates p.1.1 p.2 e))
    (fst T G).snd'.snd'.fst' (bool_or' known someScope)

theorem closure_poly :
    ComputableInPolyTime (fun p : Query × Edges => closure p.1 p.2) C G := by
  have pool := (snd K (encPair (encList W) (encPair G G))).snd'.fst'
  have count := (length_list E).comp pool
  have run := iterateWith_of_bounded_growth (step := advancePrepared)
    (id' (encIn := T)) count (const ([] : Edges)) advancePrepared_poly pool.polyBounded_length
    (fun (p : Tables) (g : Edges) =>
      (length_encList_sublist E (show (advancePrepared p g).Sublist p.2.2.1 from List.filter_sublist)).trans
        (Nat.le_add_left _ _))
  exact (run.comp prepare_poly).of_enc_eq (fun _ => rfl)

theorem quotient_poly (limit : Nat) : ComputableInPolyTime (quotient limit) Q Q := by
  have input := id'.prod (edges_poly limit)
  have table := (Batch.aliases_poly.comp closure_poly).comp input
  exact (Batch.renameQuery_poly.comp (id'.prod table)).of_enc_eq (fun _ => rfl)

theorem reduce_poly (limit : Nat) : ComputableInPolyTime (reduce limit) Q Q :=
  Ports.SingleAttachment.reduce_poly.comp (quotient_poly limit)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch.Repair
