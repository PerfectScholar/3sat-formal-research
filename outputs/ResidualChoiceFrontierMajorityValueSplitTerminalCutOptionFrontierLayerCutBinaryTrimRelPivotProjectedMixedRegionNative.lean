import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegion
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionTableNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ports (Ends Names)

set_option maxHeartbeats 1850000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev F := encForm
private abbrev T := encTriple
private abbrev V := encNames
private abbrev E := encPair N N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev S := encState
private abbrev P := encPair S E
private abbrev H := encPair P V
private abbrev M := encPair E V
private abbrev O := encOption M
private abbrev U := encList O
private abbrev BoardClause := Cslib.Logic.PL.Clause Nat

theorem sees_poly :
    ComputableInPolyTime (fun p : Names × BoardClause => sees p.1 p.2) (encPair V R) B := by
  let input := fst (encPair V R) L
  let lit := snd (encPair V R) L
  exact anyWithInput (test := fun (p : Names × BoardClause) l => p.1.contains l.1)
    (snd V R) (contains input.fst' lit.fst')

private theorem localBoard_poly :
    ComputableInPolyTime (fun p : State × Names => localBoard p.1 p.2) (encPair S V) C := by
  let inputs := fst (encPair S V) R
  let row := snd (encPair S V) R
  exact filterWithInput (test := fun (p : State × Names) c => sees p.2 c)
    (fst S V).fst' (sees_poly.comp (inputs.snd'.prod row))

private theorem outerBoard_poly :
    ComputableInPolyTime (fun p : State × Names => outerBoard p.1 p.2) (encPair S V) C := by
  let inputs := fst (encPair S V) R
  let row := snd (encPair S V) R
  exact filterWithInput (test := fun (p : State × Names) c => !sees p.2 c)
    (fst S V).fst' (bool_not.comp (sees_poly.comp (inputs.snd'.prod row)))

private theorem edges_poly : ComputableInPolyTime edges R F := by
  let joined := fst (encPair R L) L
  let x := joined.snd'.fst'
  let y := (snd (encPair R L) L).fst'
  let connect := mapWithInput (f := fun (p : BoardClause × Literal Nat) l => (p.2.1,l.1,l.1))
    (fst R L) (x.prod (y.prod y))
  exact flatMapWithInput (f := fun (c : BoardClause) l => c.map fun k => (l.1,k.1,k.1)) id' connect

theorem geometry_poly : ComputableInPolyTime geometry S F :=
  listAppend' (snd C F) ((flatMapWithInput (f := fun (_ : CNF Nat) c => edges c) id'
    (edges_poly.comp (snd C R))).comp (fst C F))

private theorem ports_poly : ComputableInPolyTime ports E V := by
  let ordered := cons' (fst N N) (cons' (snd N N) (const (encOut := V) []))
  exact (AutarkyProfile.dedup_poly N).comp ordered

private theorem rawKeys_poly :
    ComputableInPolyTime (fun p : Form × Names => rawKeys p.1 p.2) (encPair F V) V := by
  let p := fst (encPair F V) N
  let v := snd (encPair F V) N
  let names := (AutarkyProfile.dedup_poly N).comp (Pivot.names_poly.comp (fst F V))
  exact filterWithInput (test := fun (q : Form × Names) x => q.2.contains x) names (contains p.snd' v)

theorem packet_poly :
    ComputableInPolyTime (fun p : (State × Ends) × Names => packet p.1.1 p.1.2 p.2) H encPacket := by
  let args := fst P V
  let s := args.fst'
  let inside := snd P V
  let rows := Ports.body_poly.comp (s.snd'.prod inside)
  let bin := localBoard_poly.comp (s.prod inside)
  let border := ports_poly.comp args.snd'
  let inner := rawKeys_poly.comp (rows.prod inside)
  exact (bin.prod rows).prod (border.prod inner)

theorem qualifies_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (State × Ends) × Names => qualifies limit p.1.1 p.1.2 p.2) H B := by
  let keys := packet_poly.snd'.snd'
  let live := bool_not.comp ((listIsEmpty' T).comp packet_poly.fst'.snd')
  let short := unary_le' ((length_list N).comp keys) (const limit)
  exact bool_and' live short

theorem pairPick_poly (limit : Nat) :
    ComputableInPolyTime (fun p : State × Ends => pairPick limit p.1 p.2) P O := by
  let geom := geometry_poly.comp (fst S E)
  let endpoints := snd S E
  let parts := Ports.parts_poly.comp (geom.prod endpoints)
  let choices := findWithInput (test := fun (p : State × Ends) c => qualifies limit p.1 p.2 c)
    parts (qualifies_poly limit)
  exact optionMapWithInput (f := fun (p : State × Ends) c => (p.2,c))
    choices ((fst P V).snd'.prod (snd P V))

theorem pick_poly (limit : Nat) : ComputableInPolyTime (pick limit) S O := by
  let choices := RegionPeel.portPairs_poly.comp Projected.keys_poly
  let options := mapWithInput (f := fun (s : State) p => pairPick limit s p) choices (pairPick_poly limit)
  let known := findWithInput (test := fun (_ : List (Option (Ends × Names))) v => v.isSome)
    (id' (encIn := U)) (optionIsSome (snd U O))
  let first := optionElimWithInput (body := fun (_ : List (Option (Ends × Names))) p => p)
    known (const none) (snd U O)
  have same (xs : List Ends) (visit : Ends → Option (Ends × Names)) :
      ((xs.map visit).find? Option.isSome).elim none id = xs.findSome? visit := by
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      cases h : visit p with
      | none => simpa [h] using ih
      | some region => simp [h]
  exact (first.comp options).of_enc_eq (fun s => congrArg O (same _ _).symm)

theorem replace_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (State × Ends) × Names => replace limit p.1.1 p.1.2 p.2) H S := by
  let args := fst P V
  let s := args.fst'
  let inside := snd P V
  let outside := outerBoard_poly.comp (s.prod inside)
  let summary := (summary_poly limit).comp packet_poly
  let raw := Ports.exterior_poly.comp (s.snd'.prod inside)
  exact (listAppend' outside summary).prod raw

theorem step_poly (limit : Nat) : ComputableInPolyTime (step limit) S S := by
  let s := fst S M
  let info := snd S M
  have body : ComputableInPolyTime (fun p : State × (Ends × Names) =>
      replace limit p.1 p.2.1 p.2.2) (encPair S M) S :=
    (replace_poly limit).comp ((s.prod info.fst').prod info.snd')
  exact (optionElimWithInput (body := fun (s : State) (p : Ends × Names) => replace limit s p.1 p.2)
    (pick_poly limit) id' body).of_enc_eq (fun p => by
      cases h : pick limit p <;> simp [step,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
