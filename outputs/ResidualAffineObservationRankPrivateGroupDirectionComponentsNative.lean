import ResidualAffineObservationRankPrivateGroupDirectionComponentsSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query)
open AffineClauseLearning (pin pin_poly)
open PrivateGroupMass (remainder dropGroup)
open Phases (Input)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 710000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev Fmt := encPair Q K
private abbrev UK := encPair N G
private abbrev US := encList UK
private abbrev RT := encPair K KS
private abbrev E := encPair R K
private abbrev T := encList E
private abbrev O := encOption B

theorem unit_poly :
    ComputableInPolyTime (fun p : (Equations × List Nat) × Nat => unit p.1.1 p.1.2 p.2)
      (encPair (encPair G K) N) G := by
  let st := encPair (encPair G K) N
  let j := (fst st N).snd'
  let i := snd st N
  let key := pin_poly.comp (i.prod (beq i j))
  let pins := mapWithInput (f := fun (p : (Equations × List Nat) × Nat) i => pin (i,i == p.2))
    (fst (encPair G K) N).snd' key
  exact listAppend' pins (fst (encPair G K) N).fst'

theorem units_poly : ComputableInPolyTime units P US := by
  let f := (fst Fmt N)
  let j := snd Fmt N
  let row := unit_poly.comp ((f.fst'.fst'.prod f.snd').prod j)
  have tagged : ComputableInPolyTime (fun p : Frame × Nat => (p.2,unit p.1.1.1 p.1.2 p.2))
      (encPair Fmt N) UK := j.prod row
  exact (mapWithInput (f := fun (p : Frame) j => (j,unit p.1.1 p.2 j)) (snd Q K) tagged).comp frame_poly

theorem influence_poly :
    ComputableInPolyTime (fun p : Units × Nat => influence p.1 p.2) (encPair US N) K := by
  let ctx := encPair US N
  let test := phaseValue_poly.comp ((snd ctx UK).snd'.prod (fst ctx UK).snd')
  let keep := filterWithInput (test := fun (p : Units × Nat) (q : Nat × Equations) => phaseValue q.2 p.2)
    (fst US N) test
  exact (map (fst N G)).comp keep

theorem readTable_poly : ComputableInPolyTime readTable P RT := by
  let ready := encPair K US
  let v := snd ready N
  let u := (fst ready N).snd'
  let probes := mapWithInput (f := fun (p : List Nat × Units) v => influence p.2 v)
    (fst K US) (influence_poly.comp (u.prod v))
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd (encPair G K) C)
  exact ((fst K US).prod probes).comp (names.prod units_poly)

theorem lookup_poly :
    ComputableInPolyTime (fun p : ReadTable × Nat => lookup p.1 p.2) (encPair RT N) K := by
  let names := (fst RT N).fst'
  let scopes := (fst RT N).snd'
  let key := idxOfWithInput names (snd RT N)
  exact listGetDWithInput scopes key []

theorem footprint_poly :
    ComputableInPolyTime (fun p : ReadTable × Clause Nat => footprint p.1 p.2) (encPair RT R) K := by
  let ctx := encPair RT R
  let test := lookup_poly.comp ((fst ctx L).fst'.prod (snd ctx L).fst')
  exact flatMapWithInput (f := fun (p : ReadTable × Clause Nat) (l : Literal Nat) => lookup p.1 l.1) (snd RT R) test

theorem tagged_poly : ComputableInPolyTime tagged P T := by
  let ctx := encPair RT C
  let row := snd ctx R
  let scope := footprint_poly.comp ((fst ctx R).fst'.prod row)
  let run := mapWithInput (f := fun (p : ReadTable × CNF Nat) (c : Clause Nat) =>
    (c,footprint p.1 c)) (snd RT C) (row.prod scope)
  exact run.comp (readTable_poly.prod (snd (encPair G K) C))

theorem skeleton_poly : ComputableInPolyTime skeleton T C := by
  let tag := map ((id' (encIn := N)).prod (const (encOut := B) true))
  exact map (tag.comp (snd R K))

theorem groups_poly : ComputableInPolyTime groups T KS :=
  Joint.groups_poly.comp ((const (encIn := T) ([] : Equations)).prod skeleton_poly)

private theorem belongs_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => belongs p.1 p.2) (encPair K K) B := by
  let ctx := encPair K K
  let any := anyWithInput (test := fun (p : List Nat × List Nat) v => p.1.contains v) (snd K K)
    (contains (fst ctx N).fst' (snd ctx N))
  exact ((listIsEmpty' N).comp (fst K K)).ite ((listIsEmpty' N).comp (snd K K)) any

theorem selectPart_poly :
    ComputableInPolyTime (fun p : Table × List Nat => selectPart p.1 p.2) (encPair T K) C := by
  let ctx := encPair T K
  let test := belongs_poly.comp ((fst ctx E).snd'.prod (snd ctx E).snd')
  let chosen := filterWithInput (test := fun (p : Table × List Nat) (r : Entry) => belongs p.2 r.2)
    (fst T K) test
  exact (map (fst R K)).comp chosen

theorem parts_count_le (p : Input) : (parts p).length ≤ (basis p).length + 1 := by
  let f := skeleton (tagged p)
  have inside : f.distinctVars ⊆ basis p := by
    intro v hv
    obtain ⟨r,hr,sign,literal⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    obtain ⟨entry,seen,rfl⟩ := List.mem_map.mp hr
    obtain ⟨clause,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨j,hj,hit⟩ := List.mem_map.mp literal
    have eq : j = v := congrArg Prod.fst hit
    exact eq ▸ footprint_within p used hj
  have count := (CNF.nodup_distinctVars f).length_le_of_subset inside
  rw [CNF.length_distinctVars] at count
  have blocks := (ClosedComponentSqueeze.components_count f).2.trans count
  simpa only [parts,List.length_map,List.length_cons,groups,Joint.groups,Joint.scaffold,
    List.map_nil,List.append_nil] using Nat.succ_le_succ blocks

theorem parts_poly : ComputableInPolyTime parts P (encList C) := by
  let choices := cons' (const (encIn := T) ([] : List Nat)) groups_poly
  exact (mapWithInput (f := selectPart) choices selectPart_poly).comp tagged_poly

theorem decideBlock_poly (cap : Nat) : ComputableInPolyTime (decideBlock cap) P O := by
  let test := (PrivateRank.decideBlock_poly cap).comp ((fst P C).fst'.prod (snd P C))
  exact Separator.somePhase_poly.comp (mapWithInput (f := fun (p : Input) g =>
    PrivateRank.decideBlock cap (p.1,g)) parts_poly test)

theorem eligible_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible cap p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let outside := (CNF.computableInPolyTime_distinctVars N).comp (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact beq ((decideBlock_poly cap).comp ((q.fst'.prod outside).prod g)) (const (some false))

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer cap p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact (eligible_poly cap).ite ((optionSome Q).comp smaller) (const none)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

