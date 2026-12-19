import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernaryPool
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchRepairNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev F := encForm
private abbrev T := encTriple
private abbrev E := encPair N N
private abbrev K := encList N
private abbrev L := encList K
private abbrev Q := encPair F E
private abbrev P := encPair B (encPair B B)
private abbrev A := encPair F (encPair T K)
private abbrev W := encPair Q T
private abbrev G := encList E
private abbrev O := encOption Q

theorem trial_poly (phase : Phase) (word : List Bool) :
    ComputableInPolyTime (fun t => trial t phase word) A B := by
  let cfg := snd F (encPair T K)
  let p := cfg.fst'
  have data := (zip N B).comp (cfg.snd'.prod (const word))
  have table := cons' (p.fst'.prod (const phase.1)) (cons' (p.snd'.fst'.prod (const phase.2.1))
    (cons' (p.snd'.snd'.prod (const phase.2.2)) data))
  exact allWith BoundedFree.rowEval_read_poly table (fst F (encPair T K))

private theorem test_poly (cap : Nat) (phase : Phase) :
    ComputableInPolyTime (fun t => test cap t phase) A B :=
  anyConst (ConsequenceClosure.shortWords [false,true] cap) (fun w _ => trial_poly phase w)

theorem profile_poly (cap : Nat) : ComputableInPolyTime (profile cap) A P :=
  (test_poly cap oddFirst).prod ((test_poly cap oddSecond).prod (test_poly cap oddThird))

private theorem summary_poly : ComputableInPolyTime (fun t : Triple × Phase => summary t.1 t.2)
    (encPair T P) F := by
  let p := fst T P
  let b := snd T P
  let x := p.fst'
  let y := p.snd'.fst'
  let z := p.snd'.snd'
  let empty : ComputableInPolyTime (fun _ : Triple × Phase => ([] : Form)) (encPair T P) F := const []
  let eqXY := x.prod (y.prod y)
  let eqXZ := x.prod (z.prod z)
  let eqYZ := y.prod (z.prod z)
  let rowY := y.prod (x.prod z)
  let rowZ := z.prod (x.prod y)
  exact b.fst'.ite
    (b.snd'.fst'.ite (b.snd'.snd'.ite empty (cons' rowZ empty))
      (b.snd'.snd'.ite (cons' rowY empty) (cons' eqYZ empty)))
    (b.snd'.fst'.ite (b.snd'.snd'.ite (cons' p empty) (cons' eqXZ empty))
      (b.snd'.snd'.ite (cons' eqXY empty) (cons' eqXY (cons' eqXZ empty))))

private theorem graph_poly : ComputableInPolyTime (fun v : Form × Triple => graph v.1 v.2) (encPair F T) G := by
  let p := snd F T
  have first := Ports.interiorGraph_poly.comp ((fst F T).prod (p.fst'.prod p.snd'.fst'))
  exact Branch.withoutVertex_poly.comp (first.prod p.snd'.snd')

private theorem portNames_poly : ComputableInPolyTime ThreePortEdges.names T K := by
  let tail := snd N E
  exact cons' (fst N E) (cons' tail.fst' (cons' tail.snd' (const [])))

private theorem interior_poly : ComputableInPolyTime (fun v : Form × Triple => interior v.1 v.2) (encPair F T) K := by
  let p := fst (encPair F T) N
  let x := snd (encPair F T) N
  let atPort := contains (portNames_poly.comp p.snd') x
  have kept := filterWithInput (test := fun (u : Form × Triple) x => !(ThreePortEdges.names u.2).contains x)
    (Pivot.names_poly.comp (fst F T)) (bool_not.comp atPort)
  exact (AutarkyProfile.dedup_poly N).comp kept

section
attribute [local irreducible] graph interior Ports.flood

private theorem components_poly :
    ComputableInPolyTime (fun v : Edges × Names => (v.2.map (Ports.flood v.1 v.2)).dedup)
      (encPair G K) L := by
  have each : ComputableInPolyTime (fun v : Edges × Names => v.2.map (Ports.flood v.1 v.2))
      (encPair G K) L :=
    mapWithInput (f := fun (ctx : Edges × Names) x => Ports.flood ctx.1 ctx.2 x)
      (snd G K) Ports.flood_poly
  exact (AutarkyProfile.dedup_poly K).comp each

private theorem parts_poly : ComputableInPolyTime (fun v : Form × Triple => parts v.1 v.2) (encPair F T) L := by
  exact components_poly.comp (graph_poly.prod interior_poly)

end

theorem selected_poly (cap : Nat) :
    ComputableInPolyTime (fun v : Query × Triple => selected cap v.1 v.2) W L := by
  let v := fst W K
  let pins := v.fst'.snd'
  let c := snd W K
  have lo := bool_not.comp (contains c pins.fst')
  have hi := bool_not.comp (contains c pins.snd')
  have small := unary_le' ((length_list N).comp c) (const cap)
  have region := parts_poly.comp ((fst Q T).fst'.prod (snd Q T))
  have qualifies : ComputableInPolyTime (fun v : (Query × Triple) × Names =>
      !(v.2.contains v.1.1.2.1) && !(v.2.contains v.1.1.2.2) && Decidable.decide (v.2.length ≤ cap))
      (encPair W K) B := (bool_and' (bool_and' lo hi) small).of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (u : Query × Triple) c =>
    !(c.contains u.1.2.1) && !(c.contains u.1.2.2) && Decidable.decide (c.length ≤ cap))
    region qualifies

private theorem combine_poly : ComputableInPolyTime combine (encList P) P := by
  let t := snd (encList P) P
  have a := allWithInput (test := fun (_ : List Phase) v => v.1) id' t.fst'
  have b := allWithInput (test := fun (_ : List Phase) v => v.2.1) id' t.snd'.fst'
  have c := allWithInput (test := fun (_ : List Phase) v => v.2.2) id' t.snd'.snd'
  exact a.prod (b.prod c)

theorem pooled_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Form × Triple × List Names => pooled cap p.1 p.2.1 p.2.2)
    (encPair F (encPair T L)) P := by
  let context := encPair F (encPair T L)
  let v := fst context K
  let c := snd context K
  have rows := Ports.body_poly.comp (v.fst'.prod c)
  have one := (profile_poly cap).comp (rows.prod (v.snd'.fst'.prod c))
  have all := mapWithInput (f := fun (p : Form × Triple × List Names) c => profile cap (Ports.body p.1 c,p.2.1,c))
    (snd F (encPair T L)).snd' one
  exact combine_poly.comp all

set_option maxHeartbeats 1300000 in
theorem offer_poly (cap : Nat) : ComputableInPolyTime (fun v : Query × Triple => offer cap v.1 v.2) W O := by
  let grouped := encPair W L
  let prepared := id'.prod (selected_poly cap)
  let cfg := fst W L
  let q := cfg.fst'
  let p := cfg.snd'
  let scopes := snd W L
  have bits := (pooled_poly cap).comp (q.fst'.prod (p.prod scopes))
  have boundaryRows := summary_poly.comp (p.prod bits)
  have inside := (flatten N).comp scopes
  let tagged := encPair Q (encPair K F)
  have packed : ComputableInPolyTime (fun v : (Query × Triple) × List Names =>
      (v.1.1,v.2.flatten,summary v.1.2 (pooled cap v.1.1.1 v.1.2 v.2))) grouped tagged :=
    q.prod (inside.prod boundaryRows)
  let original := fst Q (encPair K F)
  let c := (snd Q (encPair K F)).fst'
  let added := (snd Q (encPair K F)).snd'
  have target := original.fst'.prod c
  have kept := Ports.exterior_poly.comp target
  have removed := Ports.body_poly.comp target
  have shrink := unary_lt' ((length_list T).comp added) ((length_list T).comp removed)
  have accepted := (optionSome Q).comp ((listAppend' kept added).prod original.snd')
  refine ((shrink.ite accepted (const none)).comp (packed.comp prepared)).of_enc_eq ?_
  intro v
  dsimp only [Function.comp_apply]
  by_cases h : (summary v.2 (pooled cap v.1.1 v.2 (selected cap v.1 v.2))).length <
      (Ports.body v.1.1 (selected cap v.1 v.2).flatten).length <;> simp [offer,replace,h]

theorem triples_poly : ComputableInPolyTime triples Q (encList T) := by
  let input := fst K E
  let abContext := encPair K E
  let lr := (fst abContext N).snd'
  let z := snd abContext N
  have above := filterWithInput (test := fun (u : Names × Ends) z => u.2.2 < z)
    input (binary_lt' lr.snd' z)
  have mk := mapWithInput (f := fun (u : Names × Ends) z => (u.2.1,u.2.2,z)) above
    (lr.fst'.prod (lr.snd'.prod z))
  have all := flatMapWithInput (f := fun (keys : Names) (p : Ends) =>
    (keys.filter fun z => p.2 < z).map fun z => (p.1,p.2,z)) Ports.Closure.pairs_poly mk
  exact all.comp Ports.Closure.keys_poly

theorem select_poly (cap : Nat) : ComputableInPolyTime (select cap) Q O := by
  have options := mapWithInput (f := fun q p => offer cap q p) triples_poly (offer_poly cap)
  exact Ports.Closure.firstAvailable_poly.comp options

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) Q Q := by
  have step := optionElimWithInput (body := fun (_ : Query) (out : Query) => out) (select_poly cap) id' (snd Q Q)
  exact step.of_enc_eq (fun q => by cases h : select cap q <;> simp [reduce,h])

open IncidentEquality.LinearImage.PhaseBatch

def afterRepair (pairCap tripleCap : Nat) (q : Query) : Query :=
  reduce tripleCap (Repair.reduce pairCap q)

theorem afterRepair_pinned (pairCap tripleCap : Nat) (q : Query) :
    Pinned (afterRepair pairCap tripleCap q) ↔ Pinned q :=
  (reduce_pinned ..).trans (Repair.reduce_pinned ..)

theorem afterRepair_poly (pairCap tripleCap : Nat) :
    ComputableInPolyTime (afterRepair pairCap tripleCap) Q Q :=
  (reduce_poly tripleCap).comp (Repair.reduce_poly pairCap)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary
