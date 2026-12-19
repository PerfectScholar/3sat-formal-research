import ResidualBinaryJoinedDeniedStarsEntry

namespace CanonicalResidual.BinaryJoinedDeniedStars

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)
open BinaryHeadBundles (Head order order_poly)
open BinaryOneHotShortening (base)

set_option maxRecDepth 19500
set_option maxHeartbeats 3100000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev H := encPair L L
private abbrev Hs := encList H
private abbrev Ts := encPair L H
private abbrev P := encPair L R
private abbrev Ps := encList P
private abbrev G := encPair L F
private abbrev T := encList G
private abbrev D := encPair F T
private abbrev V := encOption B

private def readTriple (r : Row) : Lit × Lit × Lit :=
  (r.headD (0,false),r.tail.headD (0,false),r.tail.tail.headD (0,false))

private theorem read_triple_poly : ComputableInPolyTime readTriple R Ts := by
  let list := id' (encIn := R)
  let fallback := const (encIn := R) (encOut := L) (0,false)
  let tail := (ComputableInPolyTime.tail (encA := L)).comp list
  let last := (ComputableInPolyTime.tail (encA := L)).comp tail
  exact (listHeadDWithInput list fallback).prod
    ((listHeadDWithInput tail fallback).prod (listHeadDWithInput last fallback))

private theorem exact_three_poly :
    ComputableInPolyTime (fun r : Row => decide (r.length = 3)) R B :=
  decide_eq' (length_list L) (const (encOut := encUnary) 3)

private theorem emit_poly : ComputableInPolyTime emit R Ps := by
  let x := fst L H
  let y := (snd L H).fst'
  let z := (snd L H).snd'
  let nilRow := const (encIn := Ts) (encOut := R) []
  let fromX := x.prod (cons' y (cons' z nilRow))
  let fromY := y.prod (cons' x (cons' z nilRow))
  let fromZ := z.prod (cons' x (cons' y nilRow))
  let three := cons' fromX (cons' fromY (cons' fromZ (const (encOut := Ps) [])))
  exact (exact_three_poly.ite (three.comp read_triple_poly) (const (encOut := Ps) [])).of_enc_eq (fun r => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl)

theorem pieces_poly : ComputableInPolyTime pieces F Ps :=
  flatMapWithInput (f := fun (_ : Rows) r => emit r) id' (emit_poly.comp (snd F R))

private theorem group_poly :
    ComputableInPolyTime (fun p : List Piece × Lit => group p.1 p.2) (encPair Ps L) F := by
  let ctx := fst (encPair Ps L) P
  let item := snd (encPair Ps L) P
  let chosen := filterWithInput (test := fun (p : List Piece × Lit) e => e.1 == p.2)
    (fst Ps L) (beq item.fst' ctx.snd')
  exact (map (snd L R)).comp chosen

private theorem cache_poly : ComputableInPolyTime cache Ps T := by
  let names := (AutarkyProfile.dedup_poly L).comp (map (fst L R))
  let lookup := (snd Ps L).prod group_poly
  exact mapWithInput (f := fun (ps : List Piece) l => (l,group ps l)) names lookup

theorem gather_poly : ComputableInPolyTime gather F D := by
  let core : ComputableInPolyTime base F F := filter (unary_le' (length_list L) (const (encOut := encUnary) 2))
  exact core.prod (cache_poly.comp pieces_poly)

private theorem read_poly :
    ComputableInPolyTime (fun p : Table × Lit => read p.1 p.2) (encPair T L) F := by
  let env := encPair T L
  let query := (fst env G).snd'
  let cell := snd env G
  let found := findSome_poly (offer := fun (p : Table × Lit) c => if p.2 == c.1 then some c.2 else none)
    (fst T L) ((beq query cell.fst').ite ((optionSome F).comp cell.snd') (const none))
  exact (optionGetDWithInput found (const [])).of_enc_eq (fun p => by
    simp only [read,List.lookup_eq_findSome?])

theorem packet_poly :
    ComputableInPolyTime (fun p : Data × Head => packet p.1 p.2) (encPair D H) F := by
  let frame := fst D H
  let h := snd D H
  let left := read_poly.comp (frame.snd'.prod h.fst')
  let right := read_poly.comp (frame.snd'.prod h.snd')
  let neg1 := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp h.fst'
  let neg2 := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp h.snd'
  let nilRow := const (encIn := encPair D H) (encOut := R) []
  let pins := cons' (cons' neg1 nilRow) (cons' (cons' neg2 nilRow) (const (encOut := F) []))
  exact listAppend' (listAppend' (listAppend' frame.fst' left) right) pins

private theorem refuses_poly :
    ComputableInPolyTime (fun p : Data × Head => refuses p.1 p.2) (encPair D H) B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp packet_poly)

attribute [local irreducible] refuses gather BinaryHeadBundles.heads BinaryHeadBundles.records in
private theorem disallowed_poly : ComputableInPolyTime disallowed F Hs := by
  unfold disallowed
  let proposed_poly : ComputableInPolyTime proposed F Hs :=
    BinaryHeadBundles.heads_poly.comp BinaryHeadBundles.records_poly
  let input := encPair D F
  have test : ComputableInPolyTime (fun p : (Data × Rows) × Head => refuses p.1.1 p.2)
      (encPair input H) B :=
    refuses_poly.comp ((fst input H).fst'.prod (snd input H))
  have queries : ComputableInPolyTime
      (fun p : Data × Rows => (proposed p.2).filter (refuses p.1)) input Hs :=
    filterWithInput (proposed_poly.comp (snd D F)) test
  exact (queries.comp (gather_poly.prod (id' (encIn := F)))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] order in
private theorem shorten_poly :
    ComputableInPolyTime (fun p : List Head × Row => shorten p.1 p.2) (encPair Hs R) R := by
  let known := fst Hs Ts
  let t := snd Hs Ts
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  let tail := cons' z (const (encOut := R) [])
  let xy := cons' x (cons' y (const (encOut := R) []))
  let xz := cons' x tail
  let yz := cons' y tail
  let full := cons' x (cons' y tail)
  let haveXY := contains known (order_poly.comp (x.prod y))
  let haveXZ := contains known (order_poly.comp (x.prod z))
  let haveYZ := contains known (order_poly.comp (y.prod z))
  let body := haveXY.ite xy (haveXZ.ite xz (haveYZ.ite yz full))
  let row := snd Hs R
  let applyOne := body.comp ((fst Hs R).prod (read_triple_poly.comp row))
  exact ((exact_three_poly.comp row).ite applyOne row).of_enc_eq (fun ⟨d,r⟩ => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> rfl)

attribute [local irreducible] disallowed shorten in
theorem sweep_poly : ComputableInPolyTime sweep F F := by
  let applyOne := shorten_poly.comp ((fst (encPair F Hs) R).snd'.prod (snd (encPair F Hs) R))
  let changeAll := mapWithInput (f := fun (p : Rows × List Head) r => shorten p.2 r) (fst F Hs) applyOne
  exact changeAll.comp (id'.prod disallowed_poly)

attribute [local irreducible] BinaryHeadBundles.solve sweep narrow in
theorem solve_poly : ComputableInPolyTime solve F V := by
  let first := BinaryHeadBundles.solve_poly.comp sweep_poly
  let old := BinaryHeadBundles.solve_poly
  let tryBoth := optionElimWithInput (body := fun (_ : Rows) b => some b) first old
    ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite tryBoth old).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · simp only [ite_true,Function.comp_apply]
      cases BinaryHeadBundles.solve (sweep f) <;> rfl)

#print axioms pieces_poly
#print axioms gather_poly
#print axioms packet_poly
#print axioms sweep_poly
#print axioms solve_poly

end CanonicalResidual.BinaryJoinedDeniedStars
