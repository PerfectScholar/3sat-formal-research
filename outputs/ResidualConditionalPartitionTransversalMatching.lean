import ResidualConditionalPartitionTransversalNative
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open Cslib.Complexity.BipartitePerfectMatching (maximumMatching computableInPolyTime_maximumMatching encUnaryEdges)

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

abbrev Edge := Nat × (Tag × Tag)
abbrev Data := List Edge × (List Tag × List Tag)

def incidence (s : Switch) : Data :=
  let edges := (names s).map fun v => (v,tagAt s false v,tagAt s true v)
  (edges,(edges.map fun e => e.2.1).dedup,(edges.map fun e => e.2.2).dedup)

def edgeAt (p : List Edge × (Tag × Tag)) : Option Nat :=
  (p.1.find? fun e => e.2 == p.2).map Prod.fst

def matrix (d : Data) : List Bool :=
  d.2.1.flatMap fun u => d.2.2.map fun v => (edgeAt (d.1,u,v)).isSome

def representative (p : Data × (Nat × Nat)) : Nat :=
  let u := p.1.2.1.getD p.2.1 (false,0)
  let v := p.1.2.2.getD p.2.2 (false,0)
  (edgeAt (p.1.1,u,v)).getD 0

def proposed (d : Data) : Keys :=
  (maximumMatching (matrix d) d.2.1.length).map fun e => representative (d,e)

def discover (s : Switch) : Option Keys :=
  let d := incidence s
  if d.2.1.length == d.2.2.length then
    let ks := proposed d
    if check s ks then some ks else none
  else none

theorem discover_sound {s : Switch} {ks : Keys} (hit : discover s = some ks) : Valid s ks := by
  unfold discover at hit
  dsimp only at hit
  split at hit
  · split at hit
    · rename_i ready
      obtain rfl := Option.some.inj hit
      exact (check_exact ..).mp ready
    · cases hit
  · cases hit

def projectAt (p : Query × Nat) : Option Residual :=
  (Recovery.recoverAt p).bind fun s => (discover s).map fun ks => images s ks p.1.2

theorem projectAt_exact {p : Query × Nat} {out : Residual} (hit : projectAt p = some out) :
    Satisfiable out ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  unfold projectAt at hit
  obtain ⟨s,charts,compiled⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ks,keys,rfl⟩ := Option.map_eq_some_iff.mp compiled
  exact snapshot_image_exact charts (discover_sound keys)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev C := encCNF
private abbrev R := encPair C C
private abbrev T := encPair B N
private abbrev Ts := encList T
private abbrev E := encPair N (encPair T T)
private abbrev Es := encList E
private abbrev D := encPair Es (encPair Ts Ts)
private abbrev Cs := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair Cs Cs)
private abbrev P := encPair encQuery N
private abbrev I := encPair Es (encPair T T)

theorem incidence_poly : ComputableInPolyTime incidence S D := by
  let v := snd S N
  let edge := v.prod ((tag_poly false).prod (tag_poly true))
  let x := mapWithInput (f := fun s v => (v,tagAt s false v,tagAt s true v)) names_poly edge
  let left := (CanonicalResidual.AutarkyProfile.dedup_poly T).comp (map (snd N (encPair T T)).fst')
  let right := (CanonicalResidual.AutarkyProfile.dedup_poly T).comp (map (snd N (encPair T T)).snd')
  exact (((id' (encIn := Es)).prod (left.prod right)).comp x).of_enc_eq (fun _ => rfl)

private theorem edgeAt_poly : ComputableInPolyTime edgeAt I (encOption N) := by
  let found := findWithInput (test := fun (p : List Edge × (Tag × Tag)) (e : Edge) => e.2 == p.2)
    (fst Es (encPair T T)) (beq (snd I E).snd' (fst I E).snd')
  exact optionMapWithInput (f := fun (_ : List Edge × (Tag × Tag)) (e : Edge) => e.1)
    found (snd I E).fst'

private theorem matrix_poly : ComputableInPolyTime matrix D encBits := by
  let d := encPair D T
  let src := fst d T
  let edge := edgeAt_poly.comp ((src.fst'.fst').prod (src.snd'.prod (snd d T)))
  let row := mapToBitsWithInput (f := fun (p : Data × Tag) v => (edgeAt (p.1.1,p.2,v)).isSome)
    (fst D T).snd'.snd' (optionIsSome edge)
  exact flatMapToBitsWithInput (f := fun (p : Data) u => p.2.2.map (fun v => (edgeAt (p.1,u,v)).isSome))
    (snd Es (encPair Ts Ts)).fst' row

private theorem representative_poly :
    ComputableInPolyTime representative (encPair D (encPair U U)) N := by
  let d := fst D (encPair U U)
  let ij := snd D (encPair U U)
  let u := listGetDWithInput d.snd'.fst' ij.fst' (false,0)
  let v := listGetDWithInput d.snd'.snd' ij.snd' (false,0)
  exact optionGetDWithInput (edgeAt_poly.comp (d.fst'.prod (u.prod v))) (const 0)

theorem proposed_poly : ComputableInPolyTime proposed D K := by
  let n := (length_list T).comp (snd Es (encPair Ts Ts)).fst'
  let edges := computableInPolyTime_maximumMatching.comp (matrix_poly.prod n)
  exact mapWithInput (f := fun d e => representative (d,e)) edges representative_poly

theorem discover_poly : ComputableInPolyTime discover S (encOption K) := by
  let d := encPair S D
  let axes := (snd S D).snd'
  let n := (length_list T).comp axes.fst'
  let m := (length_list T).comp axes.snd'
  let keys := proposed_poly.comp (snd S D)
  let good := check_poly.comp ((fst S D).prod keys)
  let finish := (beq n m).ite (good.ite ((optionSome K).comp keys) (const none)) (const none)
  exact (finish.comp ((id' (encIn := S)).prod incidence_poly)).of_enc_eq (fun _ => rfl)

theorem projectAt_poly : ComputableInPolyTime projectAt P (encOption R) := by
  let data := encPair P S
  let atEntry := fst data K
  let found := discover_poly.comp (snd P S)
  let build := images_poly.comp ((atEntry.snd'.prod (snd data K)).prod atEntry.fst'.fst'.snd')
  let next := optionMapWithInput (f := fun (p : (Query × Nat) × Switch) ks => images p.2 ks p.1.1.2)
    found build
  let done := optionElimWithInput (body := fun (p : Query × Nat) s =>
    (discover s).map (fun ks => images s ks p.1.2)) Recovery.recoverAt_poly (const none) next
  exact done.of_enc_eq (fun p => by cases h : Recovery.recoverAt p <;> simp [projectAt,h])

set_option maxHeartbeats 20000000 in
theorem raw_crossed_automatically_projects :
    projectAt (CanonicalResidual.AlternatingCycleParity.input 2,0) = some ([],[]) := by
  decide +kernel

def bottleneck : Switch :=
  (0,[(1,1,false),(2,2,false),(3,3,false),(4,3,false)],
     [(1,1,false),(2,1,false),(3,2,false),(4,3,false)])

theorem bottleneck_no_projection : discover bottleneck = none := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal
